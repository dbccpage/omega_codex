import Gln.ArtinConjecture.AllFields.Lifts.TwistRings.ClassGroupFrobenius
import Gln.ArtinConjecture.AllFields.Lifts.LiftingRing.TorusMap
import Gln.ArtinConjecture.AllFields.PatchedComplexes.MovedPoints.Stalk
import Gln.ArtinConjecture.AllFields.Lifts.TwistRings.GoodDefs
import Gln.ArtinConjecture.AllFields.RigidSpaces.Etale
noncomputable section
namespace ArtinAllFields.GaloisLifts.TwistRingValuations
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing CyclicPatchedModules Gal WordAlgebraLifts
open LiftingRing (𝒴 pt)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {b : LiftingRing.Base F} {S : F.Lev} {n : ℕ} {O Γ B κ 𝒪 Λ C A R k : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing B] [IsCNL B] [Field κ] [CommRing 𝒪] [CommRing Λ] [Algebra 𝒪 Λ]
  [CommRing C] [CommRing A] [CommRing R] [Field k] {Pa : Patched E O}
variable [CharP κ p] [IsAlgClosed κ] (X : Site b S n Γ B κ Pa)

theorem Site.isPatch : IsPatch p X.t := IsPatch.comp (δ := of O) (by apply MovedPoints.patch) X.baseCondition₂.st.etale

include X in
theorem Site.null_mem (w : b.null) : w.1 ∈ S.primes := X.unob.elim fun _ ⟨_, h, _⟩ => S.mem_primes.2 (h.le (h.base (b.lev.mem_primes.1 (b.ram_le (b.null_le w.2)))))

theorem TorusDiamondDecomposition.emb_apply (i j : Fin n) (a : S.H) : S.emb i a j = if j = i then a else 1 := Pi.mulSingle_apply i a j

theorem TorusDiamondDecomposition.r_loc (w : b.null) (i) {g} (d : g ∈ Dec w.1) : X.r (X.t (X.δ (S.emb i (S.loc w.1.place g)))) = 1 :=
  (congrArg Units.val ((X.x.map X.r).chr_pull X.δ _)).symm.trans <| ((X.null.toIsChain.under (fun _ m _ => m) X.centre).2 i _ (X.null_mem w) g d).trans ((congrFun₂ (X.null.null _ w.2 g d) i i).trans (Matrix.one_apply_eq i))

theorem TorusDiamondDecomposition.exists_part : ∃ N : Γ →* S.Tor (n + 1), (∀ γ ∈ X.off, N γ = 1) ∧ (∀ γ, γ / X.δ (N γ) ∈ X.off) ∧
    (∀ (w : b.null) i g, N (X.δ (S.emb i (S.loc w.1.place g))) = S.emb i (S.loc w.1.place g)) ∧
    ∀ K : Subgroup Γ, (∀ (w : b.null) i x, X.δ (S.emb i (S.incl w.1 x)) ∈ K) → ∀ γ, X.δ (N γ) ∈ K := by
  classical
  obtain ⟨N, h⟩ : ∃ N : Γ →* S.Tor (n + 1), ∀ γ i v, S.proj v (N γ i) = if v.1 ∈ b.null then S.proj v (X.ρ γ i) else 1 :=
    ⟨.mk' (fun γ i => S.part {v | v.1 ∈ b.null} (X.ρ γ i)) fun _ _ => funext (by simp), by simp [S.proj_part]⟩
  refine ⟨N, fun γ m => funext fun i => S.ext_proj fun v => by simpa [h] using fun k => m v k i, fun γ v m i => by simp [X.ρ_δ, h, m],
    fun w i g => funext fun j => S.ext_proj fun v => ?_, fun K m γ => ?_⟩
  · rw [h, X.ρ_δ, ite_eq_left_iff, TorusDiamondDecomposition.emb_apply]
    intro k
    split_ifs
    exacts [(S.proj_incl_of_ne (v := F.prime w.1.place) (fun e => k (by rw [e, F.prime_place]; exact w.2)) _).symm, rfl]
  rw [← show ∏ i, S.emb i (N γ i) = N γ from Finset.univ_prod_mulSingle _, map_prod]
  refine prod_mem fun i _ => ?_
  rw [← S.prod_incl_proj (N γ i), map_prod, map_prod]
  exact prod_mem fun v _ => if k : v.1 ∈ b.null then m ⟨_, k⟩ i _ else by simp [h, k]

theorem TorusDiamondDecomposition.ext (I : Ideal R) [IsHausdorff I R] (hp : (p : R) ∈ I) {g g' : B →+* R} (res : ∀ a, g a - g' a ∈ I)
    (off : ∀ γ ∈ X.off, g (X.t γ) = g' (X.t γ)) (dia : ∀ w i, g (X.t (X.diamondElement₃ w i)) = g' (X.t (X.diamondElement₃ w i)))
    (frob : ∀ w i, g (X.t (X.frob w i)) = g' (X.t (X.frob w i))) : g = g' := by
  refine X.isPatch.ext I (Ideal.le_radical hp) (fun γ => (IsHausdorff.eq_iff_smodEq (I := I)).2 fun k => ?_) res
  let c (g : B →+* R) := (g.toMonoidHom.comp X.t).toHomUnits
  have e (J : Ideal R) (γ) : ((c g / c g') γ).1 - 1 ∈ J ↔ g (X.t γ) - g' (X.t γ) ∈ J := by
    rw [← J.mul_unit_mem_iff_mem (c g' γ).isUnit, sub_one_mul, ← Units.val_mul, MonoidHom.div_apply, div_mul_cancel]; rfl
  obtain ⟨K, hK⟩ : ∃ K : Subgroup Γ, ∀ γ, γ ∈ K ↔ ((c g / c g') γ).1 - 1 ∈ I ^ k :=
    ⟨((Ideal.Quotient.mk (I ^ k)).toMonoidHom.comp ((Units.coeHom R).comp (c g / c g'))).ker, fun _ => Ideal.Quotient.eq⟩
  have op : IsOpen (K : Set Γ) := by
    obtain ⟨U, h⟩ := AdicCont.of_sub_one_mem (χ := c g / c g') hp (fun γ => (e I γ).2 (res _)) k
    exact Subgroup.isOpen_mono (fun γ m => (hK γ).2 (h γ m)) U.isOpen
  have z {γ} (h : g (X.t γ) = g' (X.t γ)) : γ ∈ K := by rw [hK, e, h]; simp
  obtain ⟨N, -, o, -, gen⟩ := TorusDiamondDecomposition.exists_part X
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← e, ← hK, ← div_mul_cancel γ (X.δ (N γ))]
  refine mul_mem (z (off _ (o γ))) (gen K (fun w i => ?_) γ)
  let j := X.δ.comp ((S.emb i).comp (S.incl w.1))
  have l (g : F.G) := congrArg (X.δ <| S.emb i ·) ((BaseChange₃.UnitsAndCharacters.chosenPlaceAbove₃ w.1).loc_eq S g)
  exact TorusDiamondDecomposition.mem_closed (b.shallow _ (b.null_le w.2)) (TorusDiamondDecomposition.isFrob X.frobs w).2 (K.comap j.toMonoidHom) ((K.isClosed_of_isOpen op).preimage j.continuous)
    ((congrArg (· ∈ K) (l _)).mp (z (frob w i))) ((congrArg (· ∈ K) (l _)).mp (z (dia w i)))


theorem Site.r_frob (w i) : X.r (X.t (X.frob w i)) = 1 := TorusDiamondDecomposition.r_loc X w i (TorusDiamondDecomposition.isFrob X.frobs w).1

theorem Site.congr [IsLocalRing R] [IsNoetherianRing R] (hp : (p : R) ∈ maximalIdeal R) {g g' : B →+* R} (res : ∀ a, g a - g' a ∈ maximalIdeal R) (J : Ideal R)
    (off : ∀ γ ∈ X.off, g (X.t γ) - g' (X.t γ) ∈ J) (dia : ∀ w i, g (X.t (X.diamondElement₃ w i)) - g' (X.t (X.diamondElement₃ w i)) ∈ J)
    (frob : ∀ w i, g (X.t (X.frob w i)) - g' (X.t (X.frob w i)) ∈ J) (a) : g a - g' a ∈ J := by
  obtain rfl | ne := eq_or_ne J ⊤
  · trivial
  have := Ideal.Quotient.nontrivial_iff.2 ne
  let q := Ideal.Quotient.mk J
  have := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  have := IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective
  simp only [← Ideal.Quotient.eq (I := J)] at off dia frob ⊢
  exact RingHom.congr_fun (TorusDiamondDecomposition.ext X (maximalIdeal _) (map_nonunit q _ hp) (g := q.comp g) (g' := q.comp g') (fun a => map_nonunit q _ (res a)) off dia frob) a

theorem Site.exists_pt [IsCNL C] (i : κ →+* ResidueField C) (ξ : Γ →* C) (hξ : ∀ γ, residue C (ξ γ) = i (X.r (X.t γ))) (d ω : b.null → Fin (n + 1) → C)
    (hd : ∀ w i, residue C (d w i) = 1) (hω : ∀ w i, ω w i ^ LiftingRing.Δ w.1 = 1) : ∃ g : B →+* C, (∀ a, residue C (g a) = i (X.r a)) ∧ (∀ γ ∈ X.off, g (X.t γ) = ξ γ) ∧
      (∀ w i, g (X.t (X.diamondElement₃ w i)) = ω w i) ∧ ∀ w i, g (X.t (X.frob w i)) = d w i := by
  classical
  have := charP_of_injective_ringHom i.injective p
  have hp : (p : C) ∈ maximalIdeal C := (residue_eq_zero_iff _).1 (by simp)
  obtain ⟨G, _, _, _, _, ⟨P⟩⟩ := TorusDiamondDecomposition.exists_split X.baseCondition₂.ample X.null_mem X.frobs
  have ex (j) : ∃ c : S.LevelClassGroup →* C, (∀ a, residue C (c a) = 1) ∧ ∀ w : b.null, c (S.toCl (tau w.1)) = ω w j ∧ c (S.toCl (X.φ w)) = d w j := by
    obtain ⟨χ, -, one, hχ⟩ := P.free.exists_char (maximalIdeal C) hp (d · j) fun w => Ideal.Quotient.eq.1 (hd w j)
    let t (v : Shallow S) := if h : v.1.1 ∈ b.null then ω ⟨_, h⟩ j else 1
    have ht (v) : t v ^ LiftingRing.Δ v.1.1 = 1 := by unfold t; split_ifs with h; exacts [hω ⟨_, h⟩ j, one_pow _]
    obtain ⟨c, c₁, c₂, c₃⟩ := P.chr C t ht
    have r (a) : residue C (c a) = 1 := by
      rw [← div_mul_cancel a (P.s (P.q a)), map_mul, c₃, mul_one]
      refine (Submonoid.closure_le (S := MonoidHom.mker ((residue C).toMonoidHom.comp c))).2 ?_ (P.gen a)
      rintro _ (m | ⟨v, rfl⟩) <;> change residue C (c _) = 1
      · rw [c₂ _ m, map_one]
      obtain ⟨k, e⟩ := (P.pow v).2
      exact iterateFrobenius_inj _ p k (by rw [iterateFrobenius_def, ← map_pow, c₁, ← e, ht, map_one, map_one])
    obtain ⟨u, hu⟩ : ∃ u : S.LevelClassGroup →* C, ∀ a, u a = c a⁻¹ * χ (P.q a⁻¹) := ⟨(c * (Units.coeHom C).comp (χ.comp P.q.toMonoidHom)).comp invMonoidHom, fun _ => rfl⟩
    refine ⟨u, fun a => by rw [hu, map_mul, r, one_mul]; exact Ideal.Quotient.eq.2 (one _), fun w => ⟨?_, by rw [hu, hχ, ← P.s_q, ← map_inv P.s, c₃, one_mul]⟩⟩
    have s := b.shallow _ (b.null_le w.2)
    rw [hu, show P.q (S.toCl (tau w.1))⁻¹ = 1 from (P.q.toMonoidHom.isOfFinOrder (LiftingRing.LiftRestriction.tors_toCl (LiftingRing.LiftRestriction.tau_tors s)).inv).eq_one', map_one, Units.val_one, mul_one]
    exact (c₁ ⟨⟨_, X.null_mem w⟩, s⟩).trans (dif_pos w.2)
  choose c r hc using ex
  obtain ⟨N, off, -, fix, gen⟩ := TorusDiamondDecomposition.exists_part X
  obtain ⟨χ, hχ⟩ : ∃ χ : Γ →* C, ∀ γ, χ γ = ξ (γ / X.δ (N γ)) * ∏ j, c j (S.art (N γ j)) :=
    ⟨ξ.comp (.id Γ / X.δ.toMonoidHom.comp N) * ∏ j, (c j).comp (S.art.toMonoidHom.comp ((Pi.evalMonoidHom _ j).comp N)), by simp⟩
  have one : ∀ γ, X.r (X.t (X.δ (N γ))) = 1 := gen (X.r.toMonoidHom.comp X.t).ker fun w i x => by
    obtain ⟨g, m, rfl⟩ := (BaseChange₃.UnitsAndCharacters.chosenPlaceAbove₃ w.1).lc_surj x
    rw [← BaseChange₃.UnitsAndCharacters.Ov.loc_eq]; exact TorusDiamondDecomposition.r_loc X w i m
  have : IsAdicComplete (RingHom.ker (residue C)) C := by rw [ker_residue]; infer_instance
  obtain ⟨g, ⟨hg, res⟩, -⟩ := X.isPatch.lift (residue C) residue_surjective (by simp) χ (i.comp X.r) fun γ => by
    rw [hχ, div_eq_mul_inv, ← map_inv X.δ, ← map_inv N]
    simp only [map_mul, map_prod, r, hξ, one]; simp
  have loc (w : b.null) (j) {a} (m : a ∈ Dec w.1) : g (X.t (X.δ (S.emb j (S.loc w.1.place a)))) = c j (S.toCl a) := by
    rw [hg, hχ, fix, div_self', map_one, one_mul, Fintype.prod_eq_single j fun k ne => by simp [TorusDiamondDecomposition.emb_apply, ne], TorusDiamondDecomposition.emb_apply, if_pos rfl,
      S.artin_loc (S.mem_primes.1 (X.null_mem w)) a m]
  exact ⟨g, RingHom.congr_fun res, fun γ m => by simp [hg, hχ, off γ m], fun w j => (loc w j (tau_mem (b.shallow _ (b.null_le w.2)).1)).trans (hc j w).1,
    fun w j => (loc w j (TorusDiamondDecomposition.isFrob X.frobs w).1).trans (hc j w).2⟩

theorem Site.exists_split : ∃ (G : Type) (_ : CommGroup G) (_ : TopologicalSpace G) (_ : IsFiniteZpModule p G) (_ : IsMulTorsionFree G), Nonempty (Split S X.φ G) := TorusDiamondDecomposition.exists_split X.baseCondition₂.ample X.null_mem X.frobs

end ArtinAllFields.GaloisLifts.TwistRingValuations
