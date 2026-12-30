import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelLoci.Jet
import Gln.ArtinConjecture.AllFields.GaloisPoints.GeneratorsRelations.LocalAbelianLifts
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.FlaggedLoci.GenericComponentSpan
noncomputable section
namespace ArtinAllFields.EF.ParallelLoci.ParallelWeights
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP LocalAtP.Lo Module IsLocalRing
open scoped Classical
variable {p : ℕ} [Fact p.Prime] (D : Setting p)

abbrev BaseWildPrime : Type := {v : WildPrime D.K // base D v = v}
instance : Fintype (BaseWildPrime D) := .ofInjective (β := (wildLev D.K).primes) (fun v => ⟨v.1.1, mem_wildLev.2 v.1.2⟩) fun _ _ e => Subtype.ext (Subtype.ext (Subtype.mk.inj e))
abbrev WeightVariableIndex (n : ℕ) : Type := (Σ v : BaseWildPrime D, Fin (v.1.1.place.locDeg D.K.G)) × Fin (n + 1)
abbrev Var (n b m : ℕ) : Type := {a : WeightVariableIndex D n // (RankInduction₂.blk D b).wt a.1.1.1 a.2 = none} ⊕ Fin m × Fin (n + 1)
variable {D}

theorem BaseWildPrime.isUp (v : BaseWildPrime D) : up v.1.1 = true := v.2 ▸ up_base v.1

theorem pDeg_wild (v : WildPrime D.K) : Dual.pDeg D.F v.1.place = v.1.place.locDeg D.K.G :=
  (if_pos v.2).trans (congrArg Subgroup.index (Subgroup.ext fun g => ⟨fun h => (D.split v.2 ⟨g.2, h⟩).2, fun h => D.K_le_F h⟩))

abbrev Reps (S : D.K.Lev) {m} (w : Fin m → TamePrime D.K) : Prop := IsReps D.F S.set (Sum.elim (fun v : BaseWildPrime D => v.1.1.place) fun j => (w j).1.place)

theorem exists_reps {A : D.Cls} (S : A.Level) : ∃ (m : ℕ) (w : Fin m → TamePrime D.K), Reps S.1 w := by
  obtain ⟨m, u, h⟩ := (S.isLevel.1.diff (T := pPlaces p) fun _ _ _ => Place.smul_mem_pPlaces.2).exists_reps
  have wild (w) : Wild (D.K.prime w) ↔ w ∈ pPlaces p := by rw [Wild, ← D.K.mover_smul, Place.smul_mem_pPlaces]
  have mv (w) : D.K.mover w ∈ D.F.toSubgroup := D.K_le_F (D.K.mover_mem w)
  have t (j) := mt (wild _).1 (h.mem j).2
  refine ⟨m, fun j => ⟨_, t j⟩, Sum.forall.2 ⟨fun v => S.isLevel.2 v.1.2, fun j => ?_⟩, fun w k => ?_, ?_⟩
  · simpa only [D.K.mover_smul, Sum.elim_inr] using S.2.stable _ (mv (u j)) _ (h.mem j).1
  · by_cases a : w ∈ pPlaces p
    · obtain ⟨c, e⟩ := Lo.carry_spec (D := D) ⟨_, (wild w).2 a⟩
      exact ⟨.inl ⟨_, base_base ⟨_, (wild w).2 a⟩⟩, _, mul_mem (inv_mem (mv w)) c, (mul_smul ..).trans (inv_smul_eq_iff.2 (e.trans (D.K.mover_smul w).symm))⟩
    · obtain ⟨j, g, c, e⟩ := h.surj w ⟨k, a⟩
      exact ⟨.inr j, _, mul_mem c (inv_mem (mv (u j))), by simpa [← D.K.mover_smul, mul_smul]⟩
  rintro (i | i) (j | j) g c e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e
  · have : i.1.1.place.prime D.F = j.1.1.place.prime D.F := Set.ext fun w =>
      ⟨fun ⟨a, m, k⟩ => ⟨a * g⁻¹, mul_mem m (inv_mem c), by simpa [← e, mul_smul]⟩, fun ⟨a, m, k⟩ => ⟨a * g, mul_mem m c, by rwa [mul_smul, e]⟩⟩
    exact congrArg _ (Subtype.ext (by rw [← i.2, ← j.2, LocalAtP.base, LocalAtP.base, this]))
  · exact (t j (by rw [Wild, ← e]; exact Place.smul_mem_pPlaces.2 i.1.2)).elim
  · exact (t i ((Place.smul_mem_pPlaces (g := g)).1 (e ▸ j.1.2))).elim
  · exact congrArg _ (h.inj i j _ (mul_mem (inv_mem (mv (u j))) (mul_mem c (mv (u i)))) (by simpa [mul_smul, inv_smul_eq_iff, D.K.mover_smul]))

theorem exists_frob_conj (S : D.K.Lev) (g : D.K.G) : ∃ (v : TamePrime D.K) (a k i : D.K.G), k.1 ∈ ramKer D.K.G S.set ∧ i ∈ inertiaOff D.K.G S.set ∧
    frob v.1 = a * (g * k * i) * a⁻¹ := by
  obtain ⟨q, o, -, -, off, k, -⟩ := ArtinSoluble.chebotarev (K := D.K.K) S.isLevel.1 g.2 Set.countable_empty
  have f := (isFrob_frob (D.K.prime q.w)).smul (inv_mem (D.K.mover_mem q.w))
  rw [← D.K.mover_smul, inv_smul_smul, o.isFrob.isFrob_iff] at f
  exact ⟨⟨D.K.prime q.w, fun h => off _ (D.K.mover_smul _ ▸ S.isLevel.2 h)⟩, ⟨_, D.K.mover_mem q.w⟩, g⁻¹ * ⟨_, o.isFrob.1⟩, ⟨_, f.2⟩, k,
    ⟨q.w, by simpa using off 1, f.1⟩, Subtype.ext (by simp [mul_assoc])⟩

theorem add_tors {Λ X : Type} [CommRing Λ] [IsCNL Λ] [AddCommGroup X] [Module Λ X] (pm : (p : Λ) ∈ maximalIdeal Λ) {v : D.K.Prime} {z : Dec v → X} (c : IsCont Λ z)
    (add : ∀ a b, z (a * b) = z a + z b) [IsAddTorsionFree X] (g : Dec v) (t : g.1 ∈ Tors v) : z g = 0 := by
  obtain ⟨k, pos, e⟩ := t.2.exists_pow_eq_one
  have m : g.1.1 ∈ v.D := ⟨g.2, g.1.2⟩
  rw [ArtinSoluble.cl, dif_pos m, ← map_pow] at e
  let ι (a : v.D) : Dec v := ⟨⟨a.1, a.2.2⟩, a.2.1⟩
  let f : v.D →* Multiplicative X := .mk' (fun a => .ofAdd (z (ι a))) fun a b => add (ι a) (ι b)
  obtain ⟨N, fg, mem, ev⟩ : IsCont Λ fun a => (f a).toAdd := c.comp (f := ι) (by fun_prop)
  refine (nsmul_eq_zero_iff_right pos.ne').1 (IsCont.krull fg fun n => ?_)
  let U := (Ring.jacobson Λ ^ n • N).toAddSubgroup.toSubgroup.comap f
  have hU (a) : a ∈ U ↔ (f a).toAdd ∈ Ring.jacobson Λ ^ n • N := .rfl
  have := Subgroup.mem_sInf.1 ((QuotientGroup.eq_one_iff (N := clKer v.D .univ) _).1 e) U ⟨U.isOpen_of_mem_nhds ((ev n 1).mono fun a h => (hU a).2 (by simpa using h)),
    (Abelianization.commutator_subset_ker f).trans (Subgroup.ker_le_comap ..), ⟨n, fun a => by
      rw [hU, map_pow, toAdd_pow, ← Nat.cast_smul_eq_nsmul Λ, Nat.cast_pow, ringJacobson_eq_maximalIdeal]
      exact Submodule.smul_mem_smul (Ideal.pow_mem_pow pm n) (mem a)⟩, by simp⟩
  rwa [hU, map_pow] at this

theorem exists_inertiaGenerator (v : WildPrime D.K) : ∃ γ : Fin (v.1.place.locDeg D.K.G) → Dec v.1, (∀ a, (γ a).1.1 ∈ v.1.place.I) ∧ ∀ H : Subgroup (Dec v.1), IsClosed (H : Set (Dec v.1)) →
    (∀ g : Dec v.1, g.1 ∈ Tors v.1 → g ∈ H) → (∀ a, γ a ∈ H) → ∀ g : Dec v.1, g.1.1 ∈ v.1.place.I → g ∈ H := by
  obtain ⟨B⟩ := nonempty_locBasis D.f1 v.2
  obtain ⟨ν, νI, νφ⟩ := FlaggedLoci.exists_unram v.1
  have : CompactSpace (Dec v.1) := isCompact_iff_compactSpace.1 (v.1.place.isClosed_D.preimage continuous_subtype_val).isCompact
  let l (g : Dec v.1) (i) := (B.l i g).toAdd
  have tors {a b} (e : l a = l b) : (a⁻¹ * b).1 ∈ Tors v.1 := (B.tors _).2 fun i => by rw [map_mul, map_inv, inv_mul_eq_one]; exact congrFun e i
  have img (H : Subgroup (Dec v.1)) (c : IsClosed (H : Set (Dec v.1))) : ∃ M : Submodule ℤ_[p] (_ → ℤ_[p]), ∀ x, x ∈ M ↔ x ∈ l '' H := by
    refine ⟨⟨⟨⟨l '' H, ?_⟩, 1, one_mem H, by ext; simp [l]⟩, fun a => ?_⟩, fun _ => .rfl⟩
    · rintro _ _ ⟨a, x, rfl⟩ ⟨b, y, rfl⟩; exact ⟨a * b, H.mul_mem x y, by ext; simp [l]⟩
    rintro _ ⟨g, m, rfl⟩
    exact PadicInt.denseRange_natCast.induction_on (p := fun a : ℤ_[p] => a • l g ∈ l '' H) a
      ((c.isCompact.image (f := l) (continuous_pi fun i => (B.l i).2)).isClosed.preimage (by fun_prop)) fun n => ⟨g ^ n, H.pow_mem m n, by ext; simp [l]⟩
  obtain ⟨M, hM⟩ := img ((v.1.place.I.subgroupOf _).subgroupOf _) (v.1.place.isClosed_I.preimage (continuous_subtype_val.comp continuous_subtype_val))
  generalize (⟨frob v.1, _⟩ : Dec v.1) = φ at νφ
  obtain ⟨r, b⟩ := M.basisOfPid (Pi.basisFun ℤ_[p] _)
  have le : r ≤ v.1.place.locDeg D.K.G := by
    suffices LinearIndependent ℤ_[p] (Fin.cons (l φ) (M.subtype ∘ b)) by simpa using this.fintype_card_le_finrank
    refine .fin_cons' _ _ (b.linearIndependent.map' _ M.ker_subtype) fun a y m e => by_contra fun ne => ?_
    have k : a • l φ ∈ M := (M.add_mem_iff_left (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => (b i).2) m)).1 (e ▸ zero_mem M)
    rw [PadicInt.unitCoeff_spec ne, mul_smul, M.smul_mem_iff_of_isUnit (Units.isUnit _), hM] at k
    obtain ⟨g, i, e⟩ := k
    have := Pres.hom_tors ν (tors (b := φ ^ p ^ a.valuation) (e.trans (by ext; simp [l])))
    simpa [νI g i, νφ, NeZero.ne p] using congrArg Multiplicative.toAdd this
  choose γ i e using fun a => (hM _).1 (b a).2
  refine ⟨fun a => if h : a.1 < r then γ ⟨a, h⟩ else 1, fun a => by dsimp only; split_ifs; exacts [i _, one_mem _], fun H c t k g m => ?_⟩
  obtain ⟨N, hN⟩ := img H c
  have : M ≤ N := Submodule.comap_subtype_eq_top.1 ((Submodule.eq_top_iff_forall_basis_mem b).2 fun a => (hN _).2 ⟨γ a, by simpa using k (a.castLE le), e a⟩)
  obtain ⟨a, h, e⟩ := (hN _).1 (this ((hM _).2 ⟨g, m, rfl⟩))
  simpa using H.mul_mem h (t _ (tors e))

def inertiaGenerator (v : WildPrime D.K) := (exists_inertiaGenerator v).choose
theorem inertiaGenerator_spec₂ (v : WildPrime D.K) : (∀ a, (inertiaGenerator v a).1.1 ∈ v.1.place.I) ∧ ∀ H : Subgroup (Dec v.1), IsClosed (H : Set (Dec v.1)) →
    (∀ g : Dec v.1, g.1 ∈ Tors v.1 → g ∈ H) → (∀ a, inertiaGenerator v a ∈ H) → ∀ g : Dec v.1, g.1.1 ∈ v.1.place.I → g ∈ H := (exists_inertiaGenerator v).choose_spec

end ArtinAllFields.EF.ParallelLoci.ParallelWeights
