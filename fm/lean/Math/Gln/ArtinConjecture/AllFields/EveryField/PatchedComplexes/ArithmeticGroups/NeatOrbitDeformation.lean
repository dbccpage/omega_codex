import Gln.ArtinConjecture.AllFields.Chains.PoincareDuality.SuccessiveMinima
import Gln.ArtinConjecture.AllFields.Chains.PoincareDuality.Subdivision
import Gln.ArtinConjecture.AllFields.Chains.PoincareDuality.HermitianForms
noncomputable section
open scoped Classical Pointwise
open Filter Function
namespace ArtinAllFields.EF.Sh.NeatOrbitDeformation
open ArtinAllFields.Ch ArtinAllFields.Ch.PD
open SuccessiveMinimaFlag MulAction
open ArtinSoluble.L.Op.FiniteDomination (RyshkovPolyhedron ht)
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {Δ : Subgroup (GeneralLinearOver K N)} {Λ : Submodule ℤ (Fin N → K)}

theorem short (nt : IsNeat Δ) (L : IsLat Δ Λ) (R : ℝ) : ∃ T : Set (Fin N → K), T.Finite ∧ ∀ Q ∈ RyshkovPolyhedron Λ, Submodule.span K {v | v ∈ Λ ∧ Q v ≤ R} = ⊤ →
    ∃ γ ∈ Δ, ∀ v ∈ Λ, Q v ≤ R → γ • v ∈ T := by
  obtain ⟨D, E, fD, fE, h⟩ := ArithmeticLattices.siegel K N R
  have : (Δ.subgroupOf (stabilizer (GeneralLinearOver K N) Λ)).FiniteIndex := ⟨(nt.arith.trans (ArithmeticLattices.arith L.fg L.full).symm).1.1⟩
  let g₀ := invFun fun g : GeneralLinearOver K N => g⁻¹ • Λ
  refine ⟨⋃ q : _ ⧸ Δ.subgroupOf (stabilizer (GeneralLinearOver K N) Λ), .image2 (fun M d => q.out.1⁻¹ • g₀ M • d) E D, Set.finite_iUnion fun _ => fE.image2 _ fD, fun Q r sp => ?_⟩
  obtain ⟨g, hg⟩ := ArithmeticLattices.exists_frame sp
  have mem {v} : v ∈ g⁻¹ • Λ ↔ g • v ∈ Λ := by rw [ArithmeticLattices.mem_smul, inv_inv]
  obtain ⟨e, d⟩ := h (g⁻¹ • Λ) (ArithmeticLattices.lat (ArithmeticLattices.fg_smul L.fg _) (ArithmeticLattices.Full.smul L.full _) fun a v m => mem.2 (by rw [smul_comm]; exact L.smul a _ (mem.1 m)))
    (fun v => Q (g • v)) ⟨r.1.move g, fun v m ne => r.2 _ (mem.1 m) ((smul_ne_zero_iff_ne g).2 ne)⟩ fun i => ⟨mem.2 (hg i).1, (hg i).2⟩
  have st : g₀ (g⁻¹ • Λ) * g⁻¹ ∈ stabilizer (GeneralLinearOver K N) Λ := by
    rw [mem_stabilizer_iff, mul_smul, smul_eq_iff_eq_inv_smul]; exact (invFun_eq (f := fun g : GeneralLinearOver K N => g⁻¹ • Λ) ⟨g, rfl⟩).symm
  obtain ⟨δ, o⟩ := QuotientGroup.mk_out_eq_mul (Δ.subgroupOf (stabilizer (GeneralLinearOver K N) Λ)) ⟨_, st⟩
  refine ⟨δ.1.1⁻¹, inv_mem δ.2, fun v m l => Set.mem_iUnion.2 ⟨QuotientGroup.mk ⟨_, st⟩, _, e, g⁻¹ • v, d _ (mem.2 (by rwa [smul_inv_smul])) (by rwa [smul_inv_smul]), ?_⟩⟩
  simp only [o, smul_smul, Subgroup.coe_mul]; congr 1; group

theorem exists_succ_le_pred_of_monotone {F : ℤ → CoordSubspace K N} (mono : Monotone F) (j : ℤ) : ∃ i, j ≤ i ∧ i ≤ j + 2 * N ∧ F (i + 1) ≤ F (i - 1) := by
  by_contra! no
  have up (n : ℕ) (l : n ≤ N + 1) : n ≤ Cut.rk (F (j + 2 * n - 1)) := by
    induction n with
    | zero => omega
    | succ n ih =>
      exact (ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt
        ((lt_of_le_not_ge (mono (by omega)) (no (j + 2 * n) (by omega) (by omega))).trans_le (mono (by omega))))
  simpa using (up _ le_rfl).trans (Cut.rk_le _)

def built (T : Set (Fin N → K)) : Set (SubspaceFlagVertex K N) := {v | (∀ i, v.g • Pi.single i 1 ∈ T) ∧ v.fl ⊆ Submodule.span K '' 𝒫 T}

theorem finite_built {T : Set (Fin N → K)} (f : T.Finite) : (built T).Finite :=
  Set.Finite.preimage (f := fun v : SubspaceFlagVertex K N => (fun i => v.g • (Pi.single i 1 : Fin N → K), v.fl))
    (fun v _ w _ e => Vx.ext (Units.ext (Matrix.ext_of_mulVec_single (congrFun (congrArg Prod.fst e)))) (congrArg Prod.snd e))
    ((Set.Finite.pi' fun _ => f).prod (f.powerset.image _).powerset)

variable [NeZero N] [NumberField.IsTotallyComplex K] (nt : IsNeat Δ) (L : IsLat Δ Λ)
local notation "𝐅" => SuccessiveMinimaSubspace (X := HermitianFamily.pos K N) HermitianFamily.ev Λ 0

variable (Λ) in
def IsMin (Q : HermitianFamily.pos K N) (v : SubspaceFlagVertex K N) : Prop := (∀ F, F ∈ v.fl ↔ ∃ a, sv HermitianFamily.ev Λ Q a = F) ∧
  ∀ j, 𝐅 Q j = ⊤ → ∀ i, v.g • Pi.single i 1 ∈ Λ ∧ HermitianFamily.ev (v.g • Pi.single i 1) Q.1 ≤ pw 0 j

include L
theorem ends (Q) : (∃ j, 𝐅 Q j = ⊥ ∧ ∀ i, 𝐅 Q i = ⊥ → i ≤ j) ∧ ∃ j, 𝐅 Q j = ⊤ ∧ ∀ i, 𝐅 Q i = ⊤ → j ≤ i := by
  obtain ⟨n, h⟩ := (SuccessiveMinimaFlag.bdd (HermitianFamily.isForms K N) L 0 (isCompact_singleton (x := Q))).exists
  obtain ⟨b, t⟩ := h Q rfl
  have le {i j} (b : 𝐅 Q i = ⊥) (t : 𝐅 Q j = ⊤) : i ≤ j := le_of_not_ge fun l => bot_ne_top (b.symm.trans (eq_top_mono (successiveMinimaSubspace_mono l) t))
  exact ⟨Int.exists_greatest_of_bdd ⟨_, fun _ h => le h t⟩ ⟨_, b⟩, Int.exists_least_of_bdd ⟨_, fun _ => le b⟩ ⟨_, t⟩⟩

include nt
theorem exists_min : ∃ f : HermitianFamily.pos K N → SubspaceFlagVertex K N, (∀ Q, IsMin Λ Q (f Q)) ∧ ∀ (γ : Δ) Q, f (γ • Q) = γ • f Q := by
  have h := HermitianFamily.isForms K N
  refine Fn.eqv_choice (G := Δ) (· • ·) (· • ·) (one_smul _) mul_smul mul_smul (IsMin Λ) (fun γ Q v k => ⟨fun F => ?_, fun j e i => ?_⟩) fun Q => ?_
  · refine Cut.mem_smul'.trans ((k.1 _).trans (exists_congr fun j => ?_))
    rw [← pre_sv_smul_eq_sv h L γ.2]; exact (Cut.pre _).injective.eq_iff
  · obtain ⟨m, l⟩ := k.2 j ((pre_sv_smul_eq_sv h L γ.2).symm.trans ((congrArg _ e).trans (Cut.pre _).map_top)) i
    rw [show (γ • v).g = γ.1 * v.g from rfl, mul_smul]
    exact ⟨L.stable _ γ.2 _ m, (h.ev_smul γ.1 _ Q).trans_le l⟩
  · obtain ⟨j, t, le⟩ := (ends L Q).2
    obtain ⟨g, k⟩ := ArithmeticLattices.exists_frame t
    exact ⟨⟨g, _, Monotone.isChain_range (f := sv HermitianFamily.ev Λ Q) fun _ _ => sv_le_sv_of_le⟩, ⟨fun _ => .rfl, fun j e i => ⟨(k i).1, (k i).2.trans (geomSeq_mono (le j e))⟩⟩,
      fun γ e => by rw [(h.proper Δ nt).free γ Q e, one_smul]⟩

theorem exists_built {f : HermitianFamily.pos K N → SubspaceFlagVertex K N} (hf : ∀ Q, IsMin Λ Q (f Q)) :
    ∃ T : Set _, T.Finite ∧ ∀ s, IsComparableFormList HermitianFamily.ev 0 s → ¬ (tits K N).bd (s.map f) → ∃ γ ∈ Δ, ∀ P ∈ s, γ • f P ∈ built T := by
  obtain ⟨T, fin, h⟩ := short nt L (pw 0 (2 * N + 3))
  refine ⟨T, fin, fun s k nb => ?_⟩
  obtain rfl | ne := eq_or_ne s []
  · exact ⟨1, one_mem _, nofun⟩
  obtain ⟨Q, hQ⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨j, bot, mx⟩ := (ends L Q).1
  obtain ⟨i, a, b, e⟩ := exists_succ_le_pred_of_monotone (F := 𝐅 Q) (fun _ _ => successiveMinimaSubspace_mono) (j + 1)
  have top : 𝐅 Q i = ⊤ := by_contra fun n => nb ⟨𝐅 Q i, fun e => by have := mx i e; omega, n, List.forall_mem_map.2 fun P p => ((hf P).1 _).2 ⟨pw 0 i,
    le_antisymm ((k.le p hQ (by omega)).trans (e.trans (successiveMinimaSubspace_mono (by omega)))) ((successiveMinimaSubspace_mono (by omega)).trans (e.trans (k.le hQ p (by omega))))⟩⟩
  have h := h _ (HermitianFamily.inv_mul_eval_mem_ryshkov L (geomSeq_pos (t := 0) (j := j)) (Q := Q.1) fun x m n => le_of_not_ge fun l => n (Submodule.span_eq_bot.1 bot x ⟨m, l⟩))
  have e : pw 0 j * pw 0 (2 * N + 3) = pw 0 (j + (2 * N + 3)) := (zpow_add₀ (by positivity) _ _).symm
  simp only [inv_mul_le_iff₀ geomSeq_pos, e] at h
  obtain ⟨γ, m, h⟩ := h (eq_top_mono (successiveMinimaSubspace_mono (by omega)) top)
  refine ⟨γ, m, fun P p => ?_⟩
  have top : 𝐅 P (i + 1) = ⊤ := eq_top_mono (k.le hQ p (by omega)) top
  have mem {v} (m : v ∈ Λ ∧ HermitianFamily.ev v P.1 ≤ pw 0 (i + 1)) : γ • v ∈ T := h v m.1 (k.ev_le p hQ (by omega) m.2)
  refine ⟨fun c => Set.mem_of_eq_of_mem (mul_smul γ (f P).g _) (mem ((hf P).2 _ top c)), ?_⟩
  rintro _ ⟨F, m, rfl⟩
  obtain ⟨c, l, rfl⟩ : ∃ c ≤ pw 0 (i + 1), sv HermitianFamily.ev Λ P c = F := by
    obtain ⟨c, rfl⟩ := ((hf P).1 _).1 m
    exact (le_total c (pw 0 (i + 1))).elim (⟨c, ·, rfl⟩) fun l => ⟨_, le_rfl, top.trans (eq_top_mono (sv_le_sv_of_le l) top).symm⟩
  refine ⟨_, ?_, (Submodule.map_span γ.val.mulVecLin _).symm⟩
  rintro _ ⟨v, m, rfl⟩; exact mem ⟨m.1, m.2.trans l⟩

set_option maxHeartbeats 600000 in
omit L in
theorem exists_htpy (n : ℕ) : ∃ (H : ℕ → List (SubspaceFlagVertex K N) → List (SubspaceFlagVertex K N) →₀ ℤ) (U : Finset (List (SubspaceFlagVertex K N))), (∀ t, Eqv Δ (H t) ∧ H t [] = 0) ∧
    (∀ s, (tits K N).bd s → ∀ᶠ t in atTop, ∀ u, H t s u ≠ 0 → (tits K N).bd u) ∧
    ∀ t s u, s.length = n + 1 → (dl s - bd (H t s) - cob (H t) s) u ≠ 0 → ¬ (tits K N).bd u → ∃ γ ∈ Δ, u.map (γ • ·) ∈ U := by
  have h := HermitianFamily.isForms K N
  obtain ⟨Λ, L⟩ := exists_isLat nt
  obtain ⟨f, hf, ef⟩ := exists_min nt L
  obtain ⟨T, fin, hT⟩ := exists_built nt L hf
  obtain ⟨S, oS, hS⟩ := (h.proper Δ nt).toIsLin.exists_sub (h.proper Δ nt).free (Sm := IsComparableFormList HermitianFamily.ev 0) ⟨fun γ => (isSmall h 0).act γ.1, (isSmall h 0).near⟩
  let lab : SubspaceFlagVertex K N → FibreVertex₂ K N := Vx.map id ⟨(·, 0), fun _ _ l => ⟨l, le_rfl⟩⟩
  have eb (t) (γ : Δ) (v) : back h 1 t 0 (lab (γ • v)) = γ • back h 1 t 0 (lab v) :=
    (congrArg _ (Vx.ext (by rfl) (Set.image_comm (by intro; rfl)) : lab (γ • v) = γ.1 • lab v)).trans (back_smul h γ.1)
  obtain ⟨Φ, op, hΦ⟩ : ∃ Φ : ℕ → List (SubspaceFlagVertex K N) → List (SubspaceFlagVertex K N) →₀ ℤ, (∀ t, IsOp Δ (Φ t)) ∧ ∀ t s u, s ≠ [] → Φ t s u ≠ 0 →
      ∃ r, r.map f = u ∧ IsComparableFormList HermitianFamily.ev 0 r ∧ ∀ x ∈ r, x ∈ hull (s.map fun v => back h 1 t 0 (lab v)) := by
    refine ⟨_, fun t => (isOp_map ef).comp (oS.comp (isOp_map (f := fun v => back h 1 t 0 (lab v)) (eb t))), fun t s u ne k => ?_⟩
    rw [ex_apply] at k
    obtain ⟨r, a, b⟩ := ex_ne k
    exact ⟨r, (Finsupp.single_apply_ne_zero.1 b).1.symm, hS _ r (by simpa using ne) (by simpa using a)⟩
  have := (finite_built fin).to_subtype
  refine ⟨fun t => ht (Φ t), ((List.finite_length_eq (built T) (n + 1)).image (List.map Subtype.val)).toFinset,
    fun t => ⟨(op t).eqv.ht, Finsupp.ext fun u => by_contra fun k => ?_⟩, fun s ⟨F, b, t, sh⟩ => ?_, fun t s u l k nb => ?_⟩
  · obtain ⟨m, l⟩ := ht_ne (op t).len k
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 l
    simp at m
  · filter_upwards [ev_good h L 1 (s.map lab)] with τ g u k
    refine ⟨F, b, t, fun y m => ((ht_ne (op τ).len k).1 y m).elim (sh y) fun ⟨c, le, ne, w, k, m⟩ => ?_⟩
    obtain ⟨r, rfl, -, hu⟩ := hΦ _ _ _ ne k
    obtain ⟨P, mP, rfl⟩ := List.mem_map.1 m
    have g := g 1
    simp only [one_smul, List.map_id'] at g
    have := g F 0 zero_le_one (List.forall_mem_map.2 fun v m => ⟨F, sh v m, rfl⟩) 0 0 P
      (hull_mono (List.subset_append_of_subset_left _ (by rw [List.map_map]; exact List.map_subset _ le)) (hu P mP)) (thr 1 0 F 0)
    exact ((hf P).1 _).2 ⟨pw τ (thr 1 0 F 0), (this.2 le_rfl le_rfl).antisymm (this.1 le_rfl le_rfl)⟩
  · have k : Φ t s u ≠ 0 := by rwa [(op t).bd_ht, sub_sub, sub_add_cancel, sub_sub_cancel] at k
    have len := ((op t).len _ _ k).trans l
    obtain ⟨r, rfl, sm, -⟩ := hΦ _ _ _ (List.ne_nil_of_length_eq_add_one l) k
    obtain ⟨γ, m, b⟩ := hT r sm nb
    exact ⟨γ, m, (Set.Finite.mem_toFinset _).2 ⟨((r.map f).map (γ • ·)).attachWith (· ∈ built T) (List.forall_mem_map.2 (List.forall_mem_map.2 b)),
      List.length_attachWith.trans ((List.length_map _).trans len), List.attachWith_map_subtype_val _⟩⟩

end ArtinAllFields.EF.Sh.NeatOrbitDeformation
