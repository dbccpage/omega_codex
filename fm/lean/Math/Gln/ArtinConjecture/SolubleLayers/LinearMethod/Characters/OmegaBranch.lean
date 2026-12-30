import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.GroupRingUnit
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ArtinFormalism
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ZetaForm.Limit
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms.ArtinFormalism
noncomputable section
namespace ArtinSoluble.L.CharacterCase
open C C.Mix Filter
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {K : LimitField p} {P : Places B K} {S T : Set (Place p)} {z : ArtinSoluble.P.Roots p} {t : Bool}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Mix.Coef p W] {u : WeightSign B} {ω : K.toSubgroup →ₜ* ℤ_[p]ˣ}
  {d : P.LocalDeterminantGenerators (Iwasawa W (Cl K.toSubgroup T))}

namespace CharacterBoundary
open Function
open C.Zeta.Flip.Join (mem_fixed isOpen_fixed fieldSeq ev_isLev)

theorem cancel {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module ℤ (M i)] (f g : MultilinearMap ℤ M R) (I : Ideal R)
    (reg : ∀ r ∉ I, r ∈ nonZeroDivisors R) (x) (hx : f x ∉ I) (h : ∀ y, f y * g y = 0) (y) : g y = 0 := by
  obtain ⟨s, e⟩ : ∃ s : Finset ι, ∀ i ∉ s, x i = y i := ⟨.univ, by simp⟩
  induction s using Finset.induction generalizing x y with
  | empty => obtain rfl : x = y := funext (by simpa using e); exact (reg _ hx).1 _ (h x)
  | insert i s _ ih =>
    have k (m) (n : f (update x i m) ∉ I) : g (update y i m) = 0 := ih _ n _ fun j h => by
      obtain rfl | n := eq_or_ne j i
      exacts [by simp, by simp [n, e j (by simp [n, h])]]
    by_cases m : f (update x i (y i)) ∈ I
    · simpa [k (x i) (by simpa)] using k (x i + y i) (by simpa [I.add_mem_iff_left m])
    · simpa using k _ m

section
variable {ι σ G R : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [CommRing R]

theorem app_smul (F : (ι → G) → R) (e : ι → R) (c : ι → _) : Gal.app F (fun i => e i • c i) = (∏ i, e i) * Gal.app F c := by
  obtain ⟨f, h, -⟩ := Gal.exists_multilinear F
  rw [h]; exact f.map_smul_univ e c

theorem isDet_comp {I : Type} [CA.IsCNL R] {F : Families R R I Unit} {e : G → I} {Δ : (ι → G) → R} (h : Gal.IsDet F e Δ) (k : ι ≃ σ) :
    Gal.IsDet F e fun g => Δ (g ∘ k) := by
  obtain ⟨n, _, _, D, u, P, h⟩ := h
  exact Gal.isDet_of P ((Equiv.refl n).sumCongr k.symm) fun g => by rw [h]; congr 1; ext (i | i) j <;> rfl

theorem dagger_scale {χ : G → R} {d d'} {h : σ → G → R} {c : ι → _} (H : Gal.IsDagger χ d h c) (e : ι → R) (k : ∀ g, d g = (∏ i, e i) * d' g) :
    Gal.IsDagger χ d' h fun i => e i • c i := by
  refine ⟨fun i => (map_smul _ _ _).trans (smul_eq_zero_of_right _ (H.1 i)), fun g => ?_⟩
  rw [← H.2, funext k, Gal.app_mul, show ∏ i, e i = ∏ i : Option (σ ⊕ ι), Option.elim' 1 (Sum.elim 1 e) i by simp [Option.elim'], ← app_smul]
  congr 1; funext i; rcases i with _ | _ | _ <;> simp [Option.elim']

end

theorem solve_ratio {R : Type} [Field R] {c x F r a b e y : R} (hc : c ≠ 0) (hr : r ≠ 0) (h : c * x * (F / r) = a * (b * (e * (x * y)))) :
    x * (F - r * (a * b * e * c⁻¹ * y)) = 0 := by
  field_simp at h ⊢; linear_combination h

theorem fac_eq : P.weightFactorialProduct t ((half B t).indicator 1) = 1 := Finset.prod_eq_one fun i _ => by
  by_cases h : P.emb t i ∈ half B t <;> simp [h]

variable (hω : IsBranch ω)

def fld : LimitField p := ⟨ω.ker.map K.toSubgroup.subtype, K.isOpen.isOpenMap_subtype_val _ ((GaloisDataExistence₂.smooth hω).isOpen_fiber 1)⟩

theorem le : (fld hω).toSubgroup ≤ K := Subgroup.map_subtype_le _

theorem mem (g : K.toSubgroup) : ↑g ∈ (fld hω).toSubgroup ↔ ω g = 1 := Subgroup.mem_map_iff_mem (f := K.toSubgroup.subtype) Subtype.val_injective

variable {τ : K.toSubgroup} (hτ : ω τ = -1) (hK : Ground B K)

theorem neg_ne : (-1 : ℤ_[p]ˣ) ≠ 1 := by norm_num [Units.ext_iff]

include hK in
theorem ground : Ground B (fld hω) :=
  ⟨⟨(le hω).trans hK.le.1, (le hω).trans hK.le.2⟩, fun g h => (mem hω ⟨g, hK.fixed g h⟩).mpr (hω.fixed _ h), fun g h => hK.mu g (le hω h)⟩

theorem dec_conj (g a s) : B.dec (g * a⁻¹) s = a * B.dec g s * a⁻¹ :=
  show (g * a⁻¹)⁻¹ * B.dec₀ s * (g * a⁻¹) = a * (g⁻¹ * B.dec₀ s * g) * a⁻¹ by group

include hτ

theorem reps : IsCosetReps K.toSubgroup (fld hω) fun j : Fin 2 => ↑(τ ^ j.1) := by
  refine ⟨le hω, fun _ => Subtype.prop _, fun g h => ?_, fun i j h => ?_⟩
  · obtain e | e := GaloisDataExistence₂.cases hω ⟨g, h⟩
    exacts [⟨0, (mem hω ((τ ^ 0)⁻¹ * ⟨g, h⟩)).mpr (by simp [e])⟩, ⟨1, (mem hω ((τ ^ 1)⁻¹ * ⟨g, h⟩)).mpr (by simp [e, hτ])⟩]
  have := (mem hω ((τ ^ i.1)⁻¹ * τ ^ j.1)).mp h
  fin_cases i <;> fin_cases j <;> simp [hτ, neg_ne] at this ⊢

variable (P) in
abbrev places : Places B (fld hω) where
  V := P.V × Fin 2
  g v := P.g v.1 * (τ ^ v.2.1).1⁻¹
  mem v := mul_mem (P.mem _) (inv_mem (hK.le.2 (Subtype.prop _)))
  F v := P.F v.1
  a v := P.a v.1
  s v := P.s v.1
  list v := P.list v.1
  fld v s := by
    rw [dec_conj]
    generalize τ ^ v.2.1 = a
    refine ⟨fun h => (mem hω (a * P.loc _ ⟨s, h⟩ * a⁻¹)).mpr ?_, fun h => (P.fld _ s).mpr ?_⟩
    · rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]; exact hω.triv _ (B.place_mem _) _ (B.mem_D.mpr ⟨s, rfl⟩)
    · exact (mul_mem_cancel_left a.2).mp ((mul_mem_cancel_right (inv_mem a.2)).mp (le hω h))
  reps := by
    refine ⟨fun _ => B.place_mem _, fun w h => ?_, fun ⟨v, i⟩ ⟨v', j⟩ g hg e => ?_⟩
    · obtain ⟨v, g, hg, rfl⟩ := P.reps.surj w h
      obtain ⟨j, hj⟩ := (reps hω hτ).surj g hg
      exact ⟨(v, j), _, (mem hω (⟨g, hg⟩ * (τ ^ j.1)⁻¹)).mpr (by rw [map_mul, mul_comm, ← map_mul]; exact (mem hω _).mp hj), by simp [B.place_mul, mul_smul]⟩
    lift g to K.toSubgroup using le hω hg
    simp only [B.place_mul, inv_inv, ← inv_smul_eq_iff, ← mul_smul] at e
    obtain rfl := P.reps.inj v v' _ ((τ ^ j.1)⁻¹ * (g * τ ^ i.1)).2 e
    have : ω ((τ ^ j.1)⁻¹ * (g * τ ^ i.1)) = 1 := hω.triv _ (B.place_mem _) _ e
    rw [(reps hω hτ).inj j i ((mem hω ((τ ^ j.1)⁻¹ * τ ^ i.1)).mpr (by simpa [(mem hω g).mp hg] using this))]

abbrev res (χ : Z.Twist K) : Z.Twist (fld hω) := χ.comp ⟨Subgroup.inclusion (le hω), continuous_inclusion (le hω)⟩

include hK

theorem values (hT : IsLevel K T) (un : Z.UnrOut T ω) {χ : Z.Twist K} {k S X} (a : IsAlgSeq B.toZ T χ k S X) (cr : (halfSystemType B t).Crit k) :
    IsAlgSeq B.toZ T (res hω χ) k S X ∧ ∃ (ψ : Z.Twist K) (Y : _), (∀ g, (ψ g : Qp p) = (ω g : ℤ_[p]) • (χ g : Qp p)) ∧ IsAlgSeq B.toZ T ψ k S Y ∧
      ∀ᶠ m in NatHyperfilter, (halfSystemType B t).val (fixedGrp K) (S m) ∅ (X m) * (halfSystemType B t).val (fixedGrp K) (S m) ∅ (Y m) = (halfSystemType B t).val (fixedGrp (fld hω)) (S m) ∅ (X m) := by
  classical
  have l : fixedGrp (fld hω) ≤ fixedGrp K := Subgroup.comap_mono (le hω)
  have fx := (ground hω hK).fixed
  have op := isOpen_fixed fx
  obtain ⟨n, pos, X₀, const⟩ := a.const
  refine ⟨⟨a.level, fun s h => a.lim s (le hω h), a.alg.mono fun m ⟨c, a⟩ =>
    ⟨⟨c.1.mono l, c.2, fun a i b j => c.3 a (l i) b (l j), fun v n i h k => by first | exact c.4 v n i (l h) k | exact c.4 v n i h (l k)⟩, a.res l op⟩,
    n, pos, X₀, const.mono fun m h g i => h g (l i)⟩, ?_⟩
  obtain ⟨o, ho⟩ : ∃ o : GQ → ℂ_[p], ∀ g, o g = if g ∈ fixedGrp (fld hω) then 1 else -1 := ⟨_, fun _ => rfl⟩
  have eo (g) (h : g ∈ fixedGrp K) : o g = algebraMap ℚ_[p] _ (ω ⟨ofAbsGaloisRat p g, h⟩ : ℤ_[p]) := by
    rw [ho, if_congr (show g ∈ fixedGrp (fld hω) ↔ _ from mem hω ⟨ofAbsGaloisRat p g, h⟩) rfl rfl]
    obtain e | e := GaloisDataExistence₂.cases hω ⟨ofAbsGaloisRat p g, h⟩ <;> simp [e, neg_ne]
  have sq (g) : o g ^ 2 = 1 := by simp [ho]
  have ch : Z.IsChar (fixedGrp K) .univ o := ⟨by
      rw [funext ho]
      exact (continuous_const.if (p := (· ∈ fixedGrp (fld hω))) (fun a h => ((IsClopen.frontier_eq ⟨Subgroup.isClosed_of_isOpen _ op, op⟩).le h).elim) continuous_const).continuousOn,
    by rw [ho, if_pos (one_mem _)], fun a i b j => by
      rw [eo a i, eo b j, eo _ (mul_mem i j), ← map_mul, ← PadicInt.coe_mul, ← Units.val_mul, ← map_mul]; simp only [map_mul (ofAbsGaloisRat p)]; rfl, by simp⟩
  have lv : ∀ᶠ m in NatHyperfilter, Z.IsChar (fixedGrp K) (S m) o := by
    filter_upwards [Z.los_eventually_forall (Q := fun m (x : QPlace × GQ) => x.1 ∉ S m ∧ x.2 ∈ fixedGrp K ∧ x.2 ∈ x.1.I) (P := fun _ x => x.2 ∈ fixedGrp (fld hω)) fun x h => by
      rw [eventually_and, eventually_and, Ultrafilter.eventually_not] at h
      exact (fieldSeq fx _).mp ((mem hω ⟨_, (fieldSeq hK.fixed _).mpr h.2.1⟩).mpr (un _ (mt (a.level _).mp h.1) _ (by have := h.2.2; dsimp only; exact Z.ofSeq_mem_I this)))] with m h
    exact ⟨ch.1, ch.2, ch.3, fun v n i _ _ => (ho i).trans (if_pos (h (v, i) ⟨n, ‹_›, ‹_›⟩))⟩
  obtain ⟨ψ, e⟩ : ∃ ψ : Z.Twist K, ∀ g, (ψ g : Qp p) = (ω g : ℤ_[p]) • (χ g : Qp p) :=
    ⟨.comp ⟨Units.map (algebraMap ℤ_[p] (Qp p)).toMonoidHom, Continuous.units_map _ ((continuous_algebraMap ℚ_[p] (Qp p)).comp continuous_subtype_val)⟩ ω * χ,
      fun g => (Algebra.smul_def _ _).symm⟩
  refine ⟨ψ, fun m => X m * o, e, ⟨a.level, fun s h => ?_, ?_, n, pos, X₀ * o ^ n, const.mono fun m h g i => by simp [mul_pow, h g i]⟩, ?_⟩
  · have := (mem hω ⟨_, h⟩).symm.trans (fieldSeq fx s)
    obtain c | c := GaloisDataExistence₂.cases hω ⟨_, h⟩ <;> simp only [e, c, Units.val_neg, Units.val_one, neg_smul, one_smul, map_neg, Pi.mul_apply]
    · exact (a.lim s h).congr ((this.mp c).mono fun m h => by rw [ho, if_pos h, mul_one])
    · exact (a.lim s h).neg.congr ((Ultrafilter.eventually_not.mpr (mt this.mpr (c ▸ neg_ne))).mono fun m h => by rw [ho, if_neg h, mul_neg_one])
  · filter_upwards [a.alg, lv] with m a b
    exact ⟨⟨a.1.1.mul b.1, by simp [a.1.2, b.2], fun x i y j => by simp only [Pi.mul_apply, a.1.3 x i y j, b.3 x i y j]; ring,
      fun v n i h k => by simp [a.1.4 v n i h k, b.4 v n i h k]⟩, by simpa using a.2.mul (.of_finite (isOpen_fixed hK.fixed) ch two_pos fun g _ => sq g)⟩
  filter_upwards [a.alg, lv, ev_isLev hK.fixed hT a.level] with m a b c
  rw [(good B t).val_prod (n := 2) (isOpen_fixed hK.fixed) (fun g h => by simpa using show toAbsoluteGalois p (ofAbsGaloisRat p g) ∈ (halfSystemType B t).k from ⟨hK.le.1 h, hK.le.2 h⟩) c (Set.empty_subset _) (by simp) b two_pos (.inl rfl) (fun g _ => sq g)
    ⟨_, (mem_fixed hK.fixed τ).mpr τ.2, ?_⟩ op (fun g => ?_) _ _ a.2 cr]
  · simp [Finset.prod_range_succ]
  · rw [ho, if_neg fun h => neg_ne (hτ ▸ (mem hω τ).mp ((mem_fixed fx _).mp h))]; exact .neg_one 0 (by simp)
  · rw [ho]; split_ifs with h
    exacts [iff_of_true h ⟨l h, rfl⟩, iff_of_false h (by norm_num)]

theorem map_loc {G : Type} [CommGroup G] [TopologicalSpace G] (f : K.toSubgroup →ₜ* G) (v s) :
    f (Subgroup.inclusion (le hω) ((places P hω hτ hK).loc v s)) = f (P.loc v.1 s) := by
  rw [show Subgroup.inclusion (le hω) ((places P hω hτ hK).loc v s) = τ ^ v.2.1 * P.loc v.1 s * (τ ^ v.2.1)⁻¹ from Subtype.ext (dec_conj ..)]; simp

set_option maxHeartbeats 800000 in
theorem ratio {u'} (hT : IsLevel K T) (un : Z.UnrOut T ω) (h : P.Holds W T z t u 1) (h' : (places P hω hτ hK).Holds W T z t u' 1) (hd : P.IsDets d)
    {Δ : P.Form W T} (hΔ : P.IsStrictGaloisForm ω Δ) : ∃ Δ₁ : P.Form W T, P.IsStrictGaloisForm 1 Δ₁ ∧ ∃ C, IsUnit C ∧ ∀ F r, P.Values z t u ω d F r → ∀ χ c, Crit B T t χ ((half B t).indicator 1) →
      P.IsCharacterMultivector z t χ ((half B t).indicator 1) (fun v => Mix.ev T W χ ∘ d v) c → Mix.ev T W χ r ≠ 0 → Gal.app (Mix.ev T W χ ∘ Δ₁) (P.glue c) *
        (Gal.app (Mix.ev T W χ ∘ F) (P.glue c) - Mix.ev T W χ r * (Mix.ev T W χ C * Gal.app (Mix.ev T W χ ∘ Δ) (P.glue c))) = 0 := by
  let P' := places P hω hτ hK
  have hT' := hT.mono (le hω)
  have hK' := ground hω hK
  have := System.zpFinite hT
  have := System.zpFinite hT'
  obtain ⟨w, hw, hΔ⟩ := hΔ
  have rep := GaloisDataExistence₂.isRep_univ W hT isBranch_one fun _ _ _ _ => rfl
  have rep' := GaloisDataExistence₂.isRep_univ W hT' isBranch_one fun _ _ _ _ => rfl
  obtain ⟨Δ₁, h₁⟩ := Gal.exists_isGal (GaloisDataExistence₂.defect P hK hT hw) rep
  obtain ⟨Δ', h₂⟩ := Gal.exists_isGal (GaloisDataExistence₂.defect P' hK' hT' hw) rep'
  obtain ⟨d', hd'⟩ := P'.exists_isDets W hK' hT'
  obtain ⟨_, ⟨c₁, rfl⟩, v₁⟩ := h d Δ₁ hd ⟨w, hw, h₁⟩
  obtain ⟨c₂, u₂, v₂⟩ := h' d' Δ' hd' ⟨w, hw, h₂⟩
  obtain ⟨j, _, hj⟩ : ∃ j : Iwasawa W (Cl (fld hω).toSubgroup T) →ₐ[W] Iwasawa W (Cl K.toSubgroup T), IsLocalHom j.toRingHom ∧
      ∀ g, j (Iwasawa.of W (toCl _ T g)) = Iwasawa.of W (toCl _ T (Subgroup.inclusion (le hω) g)) :=
    ⟨Iwasawa.push W (Cl.map (le hω) subset_rfl), ⟨fun x h => by rw [Iwasawa.isUnit_iff (p := p)] at h ⊢; simpa using h⟩, fun g => by simp; try rfl⟩
  have (v : P'.V) : ∃ e : Fin (P'.a v) → _, IsUnit (∏ i, e i) ∧ ∀ g, d v.1 g = (∏ i, e i) * j (d' v g) := by
    obtain ⟨e, k⟩ := Gal.IsDet.unique (hd'.baseChange hT' j.toRingHom v (χ := (universalChar W K.toSubgroup T).comp (P.loc v.1).toMonoidHom)
      fun g => ((hj _).trans (congrArg _ (map_loc hω hτ hK _ v g))).symm) (hd v.1)
    exact ⟨Pi.mulSingle ⟨0, GaloisDataExistence₂.a_pos P' v⟩ e.1, by rw [Fintype.prod_pi_mulSingle']; exact ⟨e.isUnit, congrFun k⟩⟩
  choose e ue he using this
  let κ : P'.EmbeddingIndex ≃ P.EmbeddingIndex × Fin 2 := ⟨fun x => (⟨x.1.1, x.2⟩, x.1.2), fun x => ⟨(x.1.1, x.2), x.1.2⟩, fun _ => rfl, fun _ => rfl⟩
  have h₃ := h₂.map hT'.1 (hT'.1.diff (isLevel_pPlaces _).stable).stable rep' j.toRingHom j.toRingHom fun _ => rfl
  rw [show MatRep.map _ j.toRingHom = (univ W T (K := K) 1).res (le hω) from MonoidHom.ext fun g => Matrix.ext fun _ _ => by simp [univ, hj]; try rfl] at h₃
  have tw (ω : K.toSubgroup →ₜ* ℤ_[p]ˣ) : (univ W T 1).twist ((Units.map ((algebraMap W _).comp (algebraMap ℤ_[p] W)).toMonoidHom).comp ω.toMonoidHom) = univ W T ω :=
    MonoidHom.ext fun g => Matrix.ext fun _ _ => by simp [univ]
  obtain ⟨a, art⟩ := Gal.IsDet.artin (GaloisDataExistence₂.defect P hK hT hw) (le hω) (fun w n g h => (mem hω ⟨g, h.2⟩).mpr (un w n _ h.1)) rep
    ((algebraMap W _).comp (algebraMap ℤ_[p] W)) (η := ![1, ω.toMonoidHom]) (injective_pair_iff_ne.mpr fun e => neg_ne ((DFunLike.congr_fun e τ).trans hτ).symm)
    (Fin.forall_fin_two.mpr ⟨fun _ _ => rfl, fun g => (mem hω g).mp⟩) (reps hω hτ) (isDet_comp h₃ κ) (Δ := ![Δ₁, Δ]) (Fin.forall_fin_two.mpr ⟨by rw [← tw 1] at h₁; exact h₁, by rw [← tw ω] at hΔ; exact hΔ⟩)
  refine ⟨Δ₁, ⟨w, hw, h₁⟩, _, (((u₂.map j).mul (IsUnit.prod_univ_iff.mpr ue)).mul a.isUnit).mul c₁⁻¹.isUnit, fun F r val χ c ⟨pt, cr, S, X, alg⟩ hc ne => ?_⟩
  obtain ⟨alg', ψ, Y, eψ, aY, prod⟩ := values hω hτ hK hT un alg cr
  have pt' : IsPt T (res hω χ) := ⟨fun w n g => pt.1 w n ⟨g, _⟩, fun _ => pt.2 _⟩
  have ev := pt'.eq_ev hT' ((Mix.ev T W χ).comp j) fun g => by rw [AlgHom.comp_apply, hj, pt.ev_of hT]; rfl
  replace v₂ := v₂ _ _ _ S X (fun v i => Mix.ev T W χ (e v i) • c v.1 i) pt' (fun _ => (one_smul ℤ_[p] _).symm) cr alg' (fun v => by
    obtain ⟨h, ex, dg⟩ := hc v.1
    refine ⟨h, fun i => ?_, ?_⟩
    · have a (s) : res hω χ (Lines.inK _ (B.dec (P'.g v) s)) = χ (Lines.inK _ (B.dec (P.g v.1) s)) := by
        by_cases m : s ∈ (P.F v.1).fixingSubgroup
        · rw [show Lines.inK _ _ = P'.loc v ⟨s, m⟩ from dif_pos _, show Lines.inK _ _ = P.loc v.1 ⟨s, m⟩ from dif_pos _]; exact map_loc hω hτ hK χ ..
        · rw [show Lines.inK (fld hω).toSubgroup _ = 1 from dif_neg (mt (P'.fld v s).mpr m), show Lines.inK K.toSubgroup _ = 1 from dif_neg (mt (P.fld _ s).mpr m), map_one, map_one]
      have b : (half B t).indicator (1 : GQ → ℤ) (P'.emb t ⟨v, i⟩) = (half B t).indicator 1 (P.emb t ⟨v.1, i⟩) := Set.indicator_eq_indicator (by
        simp only [half, Places.emb, P', Set.mem_setOf_eq, map_mul, AlgEquiv.mul_apply, B.mem_E₀.mp (hK.le.2 (inv_mem (τ ^ v.2.1).2))]) rfl
      have := ex i
      simp only [← a, ← b] at this
      exact this
    have a (s) : up (res hω χ) ((places P hω hτ hK).loc v s) = up χ (P.loc v.1 s) := congrArg (Units.map _) (map_loc hω hτ hK χ v s)
    simp only [a, ← ev]
    exact dagger_scale dg _ fun g => by simp only [comp_apply, he v g, map_mul, map_prod]; rfl) (by simp)
  replace art := art _ (Mix.ev T W χ).toRingHom (P.glue c) fun i => by
    classical
    have m (s : P.G i.1) : B.dec (P.g i.1) s ∈ (fld hω).toSubgroup := (mem hω (P.loc _ s)).mpr (hω.triv _ (B.place_mem _) _ (B.mem_D.mpr ⟨s, rfl⟩))
    refine ⟨fun g h => by obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h); exact ⟨trivial, m y⟩, ?_⟩
    obtain ⟨_, -, k, -⟩ := hc i.1
    refine (Finsupp.linearCombination_mapDomain ..).trans ((congrArg (Gal.val _) (funext fun s => ?_)).trans (k i.2))
    rw [comp_apply, show Lines.inK _ _ = _ from dif_pos (m s)]
    simp [cobd, univ, Matrix.mulVec, dotProduct, pt.ev_of hT]; rfl
  have top : Gal.app (fun g => Mix.ev T W χ (j (Δ' g))) ((places P hω hτ hK).glue fun v i => Mix.ev T W χ (e v i) • c v.1 i) =
      Mix.ev T W χ (∏ v, ∏ i, e v i) * (Mix.ev T W χ a * (Gal.app (Mix.ev T W χ ∘ Δ₁) (P.glue c) * Gal.app (Mix.ev T W χ ∘ Δ) (P.glue c))) := by
    refine Eq.trans ?_ (congrArg (_ * ·) ((GaloisDataExistence₂.app_comp (fun g => Mix.ev T W χ (j (Δ' g))) κ _).symm.trans (art.trans (congrArg _ (Fin.prod_univ_two _)))))
    beta_reduce
    rw [← Fintype.prod_sigma', map_prod, ← app_smul]
    refine congrArg _ (funext fun i => ?_)
    simp only [Places.glue, comp_apply, Finsupp.mapDomain_smul, ← Finsupp.mapDomain_comp, dec_conj]; rfl
  have eq := (((v₁ χ χ _ S X c pt (fun _ => (one_smul ℤ_[p] _).symm) cr alg hc (by simp)).mul (val χ ψ _ S Y c pt eψ cr aY hc ne)).congr
    (by simpa [u.parallel, u'.parallel] using prod)).unique v₂
  simp only [fac_eq, ← ev, comp_def, map_mul, Gal.app_mul, AlgHom.comp_apply, map_one, Nat.cast_one, one_mul, div_one, map_units_inv] at eq top ⊢
  rw [top] at eq
  exact solve_ratio (c₁.isUnit.map (Mix.ev T W χ)).ne_zero ne eq

end CharacterBoundary

variable (P) in
theorem Places.exists_branch (hK : Ground B K) (hω : IsBranch ω) : ∃ (K' : LimitField p) (P' : Places B K'), Ground B K' ∧
    ∀ (W : Type) [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Mix.Coef p W] z t u u' T, P.HasForms W z t u →
      Wide (halfSystemType B t) K T → Z.UnrOut T ω → P.Prim T W → P.Holds W T z t u 1 → (IsLevel K' T → P'.Holds W T z t u' 1) →
      P.Holds W T z t u ω := by
  by_cases! one : ∀ g, ω g = 1
  · obtain rfl : ω = 1 := ContinuousMonoidHom.ext one
    exact ⟨K, P, hK, by intros; assumption⟩
  obtain ⟨τ, hτ⟩ := one.imp fun g => (GaloisDataExistence₂.cases hω g).resolve_left
  refine ⟨_, CharacterBoundary.places P hω hτ hK, CharacterBoundary.ground hω hK, fun W _ _ _ _ _ _ _ z t u u' T forms hT un pr h h' d Δ hd hΔ => ?_⟩
  have := System.zpFinite hT.level
  obtain ⟨Δ₁, h₁, C, hC, lim⟩ := CharacterBoundary.ratio hω hτ hK hT.level un h (h' (hT.level.mono (CharacterBoundary.le hω))) hd hΔ
  choose a ha using P.exists_far hK
  obtain ⟨N, -, H⟩ := forms a a
  obtain ⟨F, hF, val⟩ := H ω T hω hT un d hd
  have ne {χ k} (h : Crit B T t χ k) : Mix.ev T W χ (P.den W T a a ^ N) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ (den_ne_zero hK hT.level ha ha h)
  generalize P.den W T a a ^ N = r at val ne
  obtain ⟨G, hG, eG⟩ : ∃ G, P.IsForm G ∧ ∀ χ c, Gal.app (Mix.ev T W χ ∘ G) c =
      Gal.app (Mix.ev T W χ ∘ F) c - Mix.ev T W χ r * (Mix.ev T W χ C * Gal.app (Mix.ev T W χ ∘ Δ) c) :=
    ⟨_, hF.sub ((hΔ.isForm hK hT.level hω un).mul (r * C)), fun χ c => by
      simp only [Gal.app, Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by simp; ring⟩
  have van : P.Van z t d ![Δ₁, G] (.X 0 * .X 1) := ⟨1, one_mem _, fun χ c cr e _ => by
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Matrix.cons_val_zero, Matrix.cons_val_one, eG]
    exact lim F r val χ c cr e (ne cr)⟩
  obtain ⟨x, hx, px⟩ := pr Δ₁ h₁
  obtain ⟨f, ef, sf⟩ := exists_onComm Δ₁
  obtain ⟨g, eg, sg⟩ := exists_onComm G
  have zero := CharacterBoundary.cancel f g ((nilradical _).comap (Iwasawa.mapCoeff (Cl K.toSubgroup T) (IsLocalRing.residue W)))
    (fun _ h => Iwasawa.IsPrimitive.mem_nonZeroDivisors (p := p) h) (fun i => .single ⟨x i, hx i⟩ 1) (by rw [sf x hx]; exact px) fun c => by
      rw [← van.eq_zero hK hT hd (Fin.forall_fin_two.2 ⟨h₁.isForm hK hT.level isBranch_one fun _ _ _ _ => rfl, hG⟩)
        ((MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _)) (fun v j => (c ⟨v, j⟩).mapDomain Subtype.val)
        fun v i g m => by classical obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support m); exact y.2]
      rw [map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X, ef, eg]; rfl
  refine ⟨C, hC, fun χ ψ k S ψ' y pt eq cr alg hy _ => ?_⟩
  have hχ := (crit_iff hK hT.level hω un eq).2 ⟨pt, cr, S, ψ', alg⟩
  have z := hG.app_eq_zero (fun x hx => by rw [← sg x hx, zero]) (Mix.ev T W χ).toRingHom
    (fun v => ⟨a v, (sub_ne_zero.2 fun e => (ha v).inf _ _ _ _ hχ (by
      rw [show χ _ = 1 from Units.ext (Mix.emb.injective (((pt.ev_of (W := W) hT.level _).symm.trans e).trans (map_one _).symm))]
      exact .one)).isUnit⟩) (c := y) fun v i => by
    obtain ⟨_, -, k, -⟩ := hy v
    exact (congrArg _ (funext fun g => congrArg (· - 1) (pt.ev_of (W := W) hT.level _))).trans (k i)
  convert val χ ψ k S ψ' y pt eq cr alg hy (ne hχ) using 1
  rw [map_one, div_one, eq_div_iff (ne hχ), sub_eq_zero.mp ((eG _ _).symm.trans z)]
  simp only [Function.comp_def, map_mul, Gal.app_mul]; ring

end ArtinSoluble.L.CharacterCase
