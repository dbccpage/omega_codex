import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicTowerBaseChange.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.QuadraticDescent.UnramifiedParameters
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConstants.ArtinRestriction
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.UnitImage.InertiaFromWeil
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralBaseChange.CharacterOperations
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
open NumberField IsDedekindDomain Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.TotallyRamifiedTowerDescent
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal Ine)
open LocalCorrespondence (lf WD)
open LocalCorrespondence.LF (deg)

theorem gal_iff {A : Fld} {g : AbsGaloisRat} : g ∈ Gal A ↔ ∀ x ∈ A, g x = x :=
  IntermediateField.mem_fixingSubgroup_iff _ _

theorem gal_anti {A C : Fld} (h : A ≤ C) : Gal C ≤ Gal A :=
  IntermediateField.fixingSubgroup_antitone h

variable {f : ℕ} {K K' : Fld}

theorem gal_norm (hc : ArtinGalois.Data.CycExt f K K') {g s : AbsGaloisRat} (hg : g ∈ Gal K) (hs : s ∈ Gal K') :
    g⁻¹ * s * g ∈ Gal K' := by
  obtain ⟨h, fd, hdeg, hinv, σ, hσ, hgen⟩ := hc
  refine gal_iff.2 fun x hx => ?_
  show g.symm (s (g x)) = x
  rw [gal_iff.1 hs _ (hinv g (fun a => gal_iff.1 hg _ a.2) x hx)]
  exact g.symm_apply_apply x

theorem pow_inv (hc : ArtinGalois.Data.CycExt f K K') : ∃ σ ∈ Gal K,
    ∀ g ∈ Gal K, ∃ m : ℕ, (σ ^ m)⁻¹ * g ∈ Gal K' := by
  obtain ⟨h, fd, hdeg, hinv, σ, hσ, hgen⟩ := hc
  refine ⟨σ, gal_iff.2 fun x hx => hσ ⟨x, hx⟩, fun g hg => ?_⟩
  obtain ⟨m, hm⟩ := hgen g fun a => gal_iff.1 hg _ a.2
  refine ⟨m, gal_iff.2 fun x hx => ?_⟩
  show (σ ^ m).symm (g x) = x
  rw [hm x hx]
  exact (σ ^ m).symm_apply_apply x

theorem comm_mem (hc : ArtinGalois.Data.CycExt f K K') {a b : AbsGaloisRat} (ha : a ∈ Gal K) (hb : b ∈ Gal K) :
    (a * b)⁻¹ * (b * a) ∈ Gal K' := by
  obtain ⟨σ, hσ, hp⟩ := pow_inv hc
  obtain ⟨m, hm⟩ := hp a ha
  obtain ⟨n, hn⟩ := hp b hb
  refine gal_iff.2 fun x hx => ?_
  show (a * b).symm (b (a x)) = x
  rw [AlgEquiv.symm_apply_eq]
  have key : ∀ g : AbsGaloisRat, ∀ k : ℕ, (σ ^ k)⁻¹ * g ∈ Gal K' → ∀ y ∈ K', g y = (σ ^ k) y := fun g k hk y hy => by
    have := congrArg (σ ^ k) (gal_iff.1 hk y hy)
    rwa [← AlgEquiv.mul_apply, mul_inv_cancel_left] at this
  have hst : ∀ y ∈ K', ∀ g ∈ Gal K, g y ∈ K' := fun y hy g hg => hc.2.2.2.1 g (fun z => gal_iff.1 hg _ z.2) y hy
  show b (a x) = a (b x)
  rw [key b n hn _ (hst x hx a ha), key a m hm x hx, key a m hm _ (hst x hx b hb), key b n hn x hx,
    ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, ← pow_add, ← pow_add, add_comm]

theorem ext_char (hf : 0 < f) (hc : ArtinGalois.Data.CycExt f K K') {A : Fld} (hK : K ≤ A) (hA : A ≤ K')
    (η : Gal A →* ℂˣ) (hη : ∀ g : Gal A, g.1 ∈ Gal K' → η g = 1) :
    ∃ θ : Gal K →* ℂˣ, (∀ g : Gal K, g.1 ∈ Gal K' → θ g = 1) ∧ ∀ (g : Gal A) (h : g.1 ∈ Gal K), θ ⟨g.1, h⟩ = η g := by
  obtain ⟨σ, hσ, hp⟩ := pow_inv hc
  haveI : FiniteDimensional ℚ K' := hc.2.1
  obtain ⟨d, hd, hdm⟩ : ∃ d, 0 < d ∧ σ ^ d ∈ Gal A := by
    let b := Module.finBasis ℚ K'
    have hfs : Set.Finite {q : Fin _ → Qb | ∀ k, q k ∈ (minpoly ℚ (b k : Qb)).rootSet Qb} :=
      (Set.Finite.pi fun k => Polynomial.rootSet_finite (minpoly ℚ (b k : Qb)) Qb).subset fun q hq k _ => hq k
    obtain ⟨a, c, hlt, he⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
      (f := fun m : ℕ => fun k => (σ ^ m) (b k : Qb))
      (t := {q : Fin (Module.finrank ℚ K') → Qb | ∀ k, q k ∈ (minpoly ℚ (b k : Qb)).rootSet Qb}) (fun m k => by
        have hi : IsIntegral ℚ (b k : Qb) := Algebra.IsIntegral.isIntegral _
        rw [Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hi), Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]) hfs
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    refine ⟨e + 1, e.succ_pos, gal_anti hA (gal_iff.2 fun x hx => ?_)⟩
    have hk : ∀ k, (σ ^ (e + 1)) (b k : Qb) = (b k : Qb) := fun k => by
      have h := congrFun he k
      simp only [add_assoc, pow_add σ a, AlgEquiv.mul_apply] at h
      exact ((σ ^ a).injective h).symm
    have h2 : ((σ ^ (e + 1) : AbsGaloisRat) : Qb →ₐ[ℚ] Qb).toLinearMap.comp K'.val.toLinearMap = K'.val.toLinearMap := b.ext hk
    exact LinearMap.congr_fun h2 ⟨x, hx⟩
  let m0 := Nat.find (p := fun d => 0 < d ∧ σ ^ d ∈ Gal A) ⟨d, hd, hdm⟩
  have h0 : 0 < m0 ∧ σ ^ m0 ∈ Gal A := Nat.find_spec (p := fun d => 0 < d ∧ σ ^ d ∈ Gal A) ⟨d, hd, hdm⟩
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((η ⟨σ ^ m0, h0.2⟩ : ℂˣ) : ℂ) h0.1
  have hr0 : r ≠ 0 := fun h => (η ⟨σ ^ m0, h0.2⟩).ne_zero (by rw [← hr, h, zero_pow h0.1.ne'])
  let z : ℂˣ := Units.mk0 r hr0
  have hz : z ^ m0 = η ⟨σ ^ m0, h0.2⟩ := Units.ext (by simpa [z] using hr)
  have low : ∀ m : ℕ, ∀ h : σ ^ m ∈ Gal A, z ^ m = η ⟨σ ^ m, h⟩ := fun m h => by
    have h1 : σ ^ (m % m0) ∈ Gal A := by
      have e : σ ^ m = (σ ^ m0) ^ (m / m0) * σ ^ (m % m0) := by rw [← pow_mul, ← pow_add, Nat.div_add_mod]
      rw [e] at h
      exact (Subgroup.mul_mem_cancel_left _ (pow_mem h0.2 _)).1 h
    have h2 : m % m0 = 0 := by
      by_contra hne
      exact Nat.find_min (p := fun d => 0 < d ∧ σ ^ d ∈ Gal A) ⟨d, hd, hdm⟩ (Nat.mod_lt m h0.1) ⟨Nat.pos_of_ne_zero hne, h1⟩
    obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero h2
    rw [pow_mul, hz, ← map_pow]
    exact congrArg η (Subtype.ext (pow_mul σ m0 q).symm)
  choose m hm using hp
  let F : Gal K → ℂˣ := fun g => z ^ m g.1 g.2
  have uniq : ∀ (g : AbsGaloisRat) (a b : ℕ), (σ ^ a)⁻¹ * g ∈ Gal K' → (σ ^ b)⁻¹ * g ∈ Gal K' → z ^ a = z ^ b := by
    suffices ∀ (g : AbsGaloisRat) (a b : ℕ), a ≤ b → (σ ^ a)⁻¹ * g ∈ Gal K' → (σ ^ b)⁻¹ * g ∈ Gal K' → z ^ a = z ^ b by
      intro g a b ha hb
      rcases le_total a b with h | h
      · exact this g a b h ha hb
      · exact (this g b a h hb ha).symm
    intro g a b hab ha hb
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    have h1 : σ ^ c ∈ Gal K' := by
      have := mul_mem ha (inv_mem hb)
      simpa [pow_add, _root_.mul_inv_rev, mul_assoc] using this
    rw [pow_add, low c (gal_anti hA h1), hη ⟨σ ^ c, gal_anti hA h1⟩ h1, mul_one]
  refine ⟨MonoidHom.mk' F fun a b => ?_, fun g hg => ?_, fun g h => ?_⟩
  · show z ^ _ = z ^ _ * z ^ _
    rw [← pow_add]
    refine uniq (a * b : Gal K).1 _ _ (hm _ _) ?_
    have h1 := gal_norm hc (pow_mem hσ (m b.1 b.2)) (hm a.1 a.2)
    have := mul_mem h1 (hm b.1 b.2)
    simpa [pow_add, _root_.mul_inv_rev, mul_assoc] using this
  · show z ^ _ = 1
    exact (uniq g.1 _ 0 (hm _ _) (by simpa using hg)).trans (pow_zero z)
  · show z ^ m g.1 h = η g
    have h1 := gal_anti hA (hm g.1 h)
    have h2 : σ ^ m g.1 h ∈ Gal A := by
      have := mul_mem g.2 (inv_mem h1)
      simpa [_root_.mul_inv_rev] using this
    rw [low _ h2]
    have e : (⟨σ ^ m g.1 h, h2⟩ : Gal A) * ⟨_, h1⟩ = g := Subtype.ext (mul_inv_cancel_left _ _)
    have e2 := congrArg η e
    rw [map_mul, hη ⟨_, h1⟩ (hm g.1 h), mul_one] at e2
    exact e2

section loc
variable {A : Fld} [NumberField A] {v : RamanujanSelberg.Pl A}

theorem over_conj {i i' : Qb →+* (lf v).Kb} (hi : RegularReciprocity.St.Over v i) (hi' : RegularReciprocity.St.Over v i') :
    ∃ τ ∈ Gal A, ∀ z, i' z = i (τ z) := by
  haveI : CharZero (lf v).Kb := (RingHom.charZero_iff i.injective).1 inferInstance
  have hr : ∀ z, ∃ y, i y = i' z := fun z => by
    have hx : IsIntegral ℚ z := Algebra.IsIntegral.isIntegral z
    have h : Polynomial.aeval (i'.toRatAlgHom z) (minpoly ℚ z) = 0 := by
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    have hs := ((IsAlgClosed.splits ((minpoly ℚ z).map (algebraMap ℚ Qb))).image_rootSet i.toRatAlgHom)
    obtain ⟨y, -, hy⟩ : i' z ∈ i.toRatAlgHom '' (minpoly ℚ z).rootSet Qb := by
      rw [hs, Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hx)]
      exact h
    exact ⟨y, hy⟩
  choose t ht using hr
  let φ : Qb →+* Qb :=
    { toFun := t
      map_one' := i.injective (by rw [ht, map_one, map_one])
      map_mul' := fun a b => i.injective (by rw [map_mul, ht, ht, ht, map_mul])
      map_zero' := i.injective (by rw [ht, map_zero, map_zero])
      map_add' := fun a b => i.injective (by rw [map_add, ht, ht, ht, map_add]) }
  have hb : Function.Bijective φ.toRatAlgHom := Algebra.IsAlgebraic.algHom_bijective _
  refine ⟨AlgEquiv.ofBijective φ.toRatAlgHom hb, gal_iff.2 fun a ha => i.injective ((ht a).trans ?_),
    fun z => (ht z).symm⟩
  exact (hi' ⟨a, ha⟩).trans (hi ⟨a, ha⟩).symm

def img {i : Qb →+* (lf v).Kb} (hi : RegularReciprocity.St.Over v i) (u : (lf v).W) : Gal A :=
  ⟨(ArtinGaloisProofs.e_loc3.img_ex hi u).choose, (ArtinGaloisProofs.e_loc3.img_ex hi u).choose_spec.2⟩

theorem img_spec {i : Qb →+* (lf v).Kb} (hi : RegularReciprocity.St.Over v i) (u : (lf v).W) : RegularReciprocity.St.IsWeilGroupImage i u (img hi u).1 :=
  (ArtinGaloisProofs.e_loc3.img_ex hi u).choose_spec.1

def weilToGaloisHom {i : Qb →+* (lf v).Kb} (hi : RegularReciprocity.St.Over v i) : (lf v).W →* Gal A :=
  MonoidHom.mk' (img hi) fun a b => Subtype.ext (ArtinGaloisProofs.e_loc3.img_uniq (img_spec hi _) fun z => by
    show i ((img hi a).1 ((img hi b).1 z)) = _
    rw [img_spec hi a, img_spec hi b]
    rfl)

theorem img_conj {i i' : Qb →+* (lf v).Kb} {τ : AbsGaloisRat} (hτ : ∀ z, i' z = i (τ z)) {u : (lf v).W} {s : AbsGaloisRat}
    (h : RegularReciprocity.St.IsWeilGroupImage i' u s) : RegularReciprocity.St.IsWeilGroupImage i u (τ * s * τ⁻¹) := fun x => by
  show i (τ (s (τ.symm x))) = _
  rw [← hτ, h, hτ, τ.apply_symm_apply]

theorem img_open {i : Qb →+* (lf v).Kb} (hi : RegularReciprocity.St.Over v i) (C : Fld) [NumberField C] :
    ∃ S : Set (lf v).W, IsOpen S ∧ 1 ∈ S ∧ ∀ u ∈ S, deg u = 0 ∧ (img hi u).1 ∈ Gal C := by
  let b := Module.finBasis ℚ C
  let M : IntermediateField (lf v).K (lf v).Kb := IntermediateField.adjoin _ (Set.range fun k => i (b k : Qb))
  haveI : Finite (Set.range fun k => i (b k : Qb)) := Set.finite_range _
  haveI : FiniteDimensional (lf v).K M :=
    IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  refine ⟨{w : (lf v).W | w.1 ∈ (M.fixingSubgroup : Set ((lf v).Kb ≃ₐ[(lf v).K] (lf v).Kb)) ×ˢ ({1} : Set (Multiplicative ℤ))},
    (M.fixingSubgroup_isOpen.prod (isOpen_discrete ({1} : Set (Multiplicative ℤ)))).preimage continuous_subtype_val, ⟨one_mem _, rfl⟩,
    fun u hu => ⟨by show Multiplicative.toAdd u.1.2 = 0; rw [Set.mem_singleton_iff.1 hu.2]; rfl, ?_⟩⟩
  refine gal_iff.2 fun x hx => ?_
  have hk : ∀ k, (img hi u).1 (b k : Qb) = (b k : Qb) := fun k => i.injective ((img_spec hi u _).trans
    (hu.1 ⟨_, IntermediateField.subset_adjoin _ _ (Set.mem_range_self k)⟩))
  have e : ((img hi u).1 : Qb →ₐ[ℚ] Qb).toLinearMap.comp C.val.toLinearMap = C.val.toLinearMap := b.ext hk
  exact LinearMap.congr_fun e ⟨x, hx⟩

end loc

def chD {x : LocalCorrespondence.LF} (c : x.W →* ℂˣ) (S : Set x.W) (hS : IsOpen S) (h1 : 1 ∈ S) (hc : ∀ u ∈ S, c u = 1) : WD x 1 where
  ρ := { toFun := fun w => (c w : ℂ) • (1 : LocalCorrespondence.Mat 1)
         map_one' := by simp
         map_mul' := fun a b => by simp [map_mul, smul_smul, mul_comm] }
  N := 0
  smooth := by
    let r : x.W →* LocalCorrespondence.Mat 1 :=
      { toFun := fun w => (c w : ℂ) • (1 : LocalCorrespondence.Mat 1)
        map_one' := by simp
        map_mul' := fun a b => by simp [map_mul, smul_smul, mul_comm] }
    show IsOpen {w | r w = 1}
    exact Subgroup.isOpen_of_mem_nhds r.ker (g := 1) <| Filter.mem_of_superset (hS.mem_nhds h1) fun w hw => by
      show (c w : ℂ) • (1 : LocalCorrespondence.Mat 1) = 1
      rw [hc w hw, Units.val_one, one_smul]
  nil := IsNilpotent.zero
  rel := fun _ => by simp
  ss := fun w => by
    show Module.End.IsSemisimple (Matrix.mulVecLin ((c w : ℂ) • (1 : LocalCorrespondence.Mat 1)))
    rw [show Matrix.mulVecLin ((c w : ℂ) • (1 : LocalCorrespondence.Mat 1)) = (c w : ℂ) • (LinearMap.id : (Fin 1 → ℂ) →ₗ[ℂ] Fin 1 → ℂ) from by
        ext a i; simp]
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (p := Polynomial.X - Polynomial.C (c w : ℂ)) (Polynomial.irreducible_X_sub_C _).squarefree ?_
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    exact sub_self _

theorem chD_apply {x : LocalCorrespondence.LF} (c : x.W →* ℂˣ) (S : Set x.W) (hS : IsOpen S) (h1 : 1 ∈ S) (hc : ∀ u ∈ S, c u = 1)
    (u : x.W) : (chD c S hS h1 hc).ρ u = (c u : ℂ) • (1 : LocalCorrespondence.Mat 1) := rfl

theorem sum_one {x : LocalCorrespondence.LF} {n : ℕ} {U : Fin n → WD x 1} {V : WD x n} (h : WD.IsSum U 0 V) {g : x.W}
    (hg : V.ρ g = 1) (k : Fin n) : (U k).ρ g 0 0 = 1 := by
  obtain ⟨-, j, ht, hj⟩ := h
  have h0 := ArtinGaloisProofs.F8T_tower.cols_mul (V.ρ g) j (fun i => (U i).ρ g 0 0) fun i => by
    rw [(hj i).2 g]
    nth_rewrite 1 [ArtinGaloisProofs.CyclicTowerPrimeRefinement.one_mat ((U i).ρ g)]
    simp [LocalCorrespondence.LF.nrm]
  rw [hg, one_mul] at h0
  have h2 := (ArtinGaloisProofs.F8T_tower.cols_unit ht).mul_left_cancel (h0.symm.trans (mul_one _).symm)
  have h3 := congrFun (congrFun h2 k) k
  simpa using h3

end ArtinGaloisProofs.TotallyRamifiedTowerDescent
