import Gln.AbelianVarieties.UniformBounds.TorsionCoordinates

set_option autoImplicit false
noncomputable section
namespace AbelianUniformBounds.P.TorsionTransfer
open AbelianTheorem CategoryTheory AlgebraicGeometry MonObj Matrix Multiplicative
open SiegelZilberPink (SymplecticIndex)
open SiegelZilberPink.MumfordTateComplexityBound (Fld)

theorem reduceMod_mul_of_fintype {I : Type} [Fintype I] [DecidableEq I] (n : ℕ+) (a b : Matrix I I ProfiniteIntegerRing) :
    rd n (a * b) = rd n a * rd n b :=
  Matrix.map_mul (f := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp ProfiniteIntegerRing.subtype)

variable {K : Ground}

theorem cm (e : Algebraic →+* ℂ) {k : Fld} (r : FixingAutomorphisms k →* Gal K) (c : FixingAutomorphisms k →* FixingAutomorphisms k) (hr : Res e r)
    (hc : IsBar c) (s : FixingAutomorphisms k) (x : Algebraic) (hx : IsCM x) : r (c s) x = r s x := by
  obtain ⟨y, hy⟩ := hx
  have h : e (r s y) = starRingEnd ℂ (e (r s x)) := hy (e.comp (r s : Algebraic →+* Algebraic))
  apply e.injective
  calc e (r (c s) x) = (c s).1 (e x) := hr _ _
    _ = starRingEnd ℂ (s.1 (starRingEnd ℂ (e x))) := hc _ _
    _ = starRingEnd ℂ (e (r s y)) := by rw [← hy e, hr]
    _ = e (r s x) := by rw [h, Complex.conj_conj]

theorem vec {A : AbelianVariety K} {g : ℕ} (Φ : Fr A g) (e : Algebraic →+* ℂ) {k : Fld} (r : FixingAutomorphisms k →* Gal K)
    (c : FixingAutomorphisms k →* FixingAutomorphisms k) (hr : Res e r) (hc : IsBar c) (n : ℕ+) (p : SymplecticIndex g → ZMod n)
    (hP : ∀ s : Gal K, (∀ x, IsCM x → s x = x) → act s (Φ.t n (ofAdd p)) = Φ.t n (ofAdd p)) (s : FixingAutomorphisms k) :
    rd n ((Φ.L.comap r).ρ (c s)) *ᵥ p = rd n ((Φ.L.comap r).ρ s) *ᵥ p := by
  have hu : ∀ x, IsCM x → ((r s)⁻¹ * r (c s)) x = x := fun x hx => by
    rw [AlgEquiv.mul_apply, cm e r c hr hc s x hx, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  have h1 : rd n (Φ.L.ρ ((r s)⁻¹ * r (c s))) *ᵥ p = p := by
    have h := hP _ hu
    rw [Φ.law] at h
    exact ofAdd.injective ((Φ.tors n).1 h)
  show rd n (Φ.L.ρ (r (c s))) *ᵥ p = rd n (Φ.L.ρ (r s)) *ᵥ p
  conv_lhs => rw [← mul_inv_cancel_left (r s) (r (c s))]
  rw [map_mul, reduceMod_mul_of_fintype, ← Matrix.mulVec_mulVec, h1]

def pr (K : Ground) : Over.mk (specMap (algebraMap K Algebraic)) ⟶ Over.mk (specMap (RingHom.id K)) :=
  Over.homMk (specMap (algebraMap K Algebraic)) (by simp [specMap])

theorem geometricPoint_comp_injective {A : AbelianVariety K} : Function.Injective fun P : A.Point (RingHom.id K) => pr K ≫ P := by
  intro P Q h
  haveI : Epi (specMap (algebraMap K Algebraic)) := Flat.epi_of_flat_of_surjective _
  have h' : specMap (algebraMap K Algebraic) ≫ P.left = specMap (algebraMap K Algebraic) ≫ Q.left :=
    congrArg CommaMorphism.left h
  exact Over.OverMorphism.ext ((cancel_epi _).1 h')

theorem galoisAct_rationalPoint {A : AbelianVariety K} (s : Gal K) (P : A.Point (RingHom.id K)) : act s (pr K ≫ P) = pr K ≫ P := by
  unfold act
  rw [← Category.assoc]
  congr 1
  ext
  simp only [Over.comp_left, Over.homMk_left, pr, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext s.commutes)

theorem isOfFinOrder_geometricPoint {A : AbelianVariety K} (P : A.Point (RingHom.id K)) (h : IsOfFinOrder P) :
    IsOfFinOrder (pr K ≫ P) := by
  obtain ⟨n, hn, hPn⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, by rw [← MonObj.comp_pow, hPn, MonObj.comp_one]⟩

end AbelianUniformBounds.P.TorsionTransfer

open AbelianTheorem CategoryTheory AlgebraicGeometry MonObj Matrix Multiplicative in
theorem AbelianUniformBounds.P.torsion_transfer : AbelianUniformBounds.TorsionCMTransfer := by
  unfold AbelianUniformBounds.TorsionCMTransfer AbelianUniformBounds.Var
  intro K _ A _ e g Φ k r c X Y hr hc hXY ht
  obtain ⟨m, hm⟩ : ∃ m : ℕ+, (m : ℕ) = X.factorial := ⟨⟨X.factorial, Nat.factorial_pos X⟩, rfl⟩
  obtain ⟨N, hN0, hNX, hN⟩ := ht m
  have key : ∀ P : AbelianUniformBounds.Geo A, (∀ s : AbelianUniformBounds.Gal K, (∀ x, AbelianUniformBounds.IsCM x → s x = x) → AbelianUniformBounds.act s P = P) → ∀ n : ℕ+,
      P ^ (n : ℕ) = 1 → ∃ p, Φ.t n (ofAdd p) = P ∧
        ∀ s, AbelianUniformBounds.rd n ((Φ.L.comap r).ρ (c s)) *ᵥ p = AbelianUniformBounds.rd n ((Φ.L.comap r).ρ s) *ᵥ p := by
    intro P hfix n hn
    obtain ⟨p, hp⟩ := MonoidHom.mem_range.1 (((Φ.tors n).2 P).2 hn)
    have hp' : Φ.t n (ofAdd (toAdd p)) = P := by simpa using hp
    exact ⟨toAdd p, hp', AbelianUniformBounds.P.TorsionTransfer.vec Φ e r c hr hc n _ (fun s hs => by rw [hp']; exact hfix s hs)⟩
  have hS : {P : AbelianUniformBounds.Geo A | IsOfFinOrder P ∧ ∀ s : AbelianUniformBounds.Gal K, (∀ x, AbelianUniformBounds.IsCM x → s x = x) → AbelianUniformBounds.act s P = P} ⊆
      (fun p => Φ.t m (ofAdd p)) ''
        ↑(Fintype.piFinset fun _ : SiegelZilberPink.SymplecticIndex g => Finset.univ.filter fun x : ZMod m => N • x = 0) := by
    rintro P ⟨hf, hfix⟩
    obtain ⟨n0, hn0⟩ : ∃ n0 : ℕ+, (n0 : ℕ) = orderOf P := ⟨⟨orderOf P, hf.orderOf_pos⟩, rfl⟩
    obtain ⟨p0, hp0, hv0⟩ := key P hfix n0 (by rw [hn0]; exact pow_orderOf_eq_one P)
    obtain ⟨N0, h00, h0X, h0⟩ := ht n0
    have hP0 : P ^ N0 = 1 := by rw [← hp0, ← map_pow, ← ofAdd_nsmul, h0 p0 hv0, ofAdd_zero, map_one]
    obtain ⟨j, hj⟩ := Nat.dvd_factorial h00 h0X
    obtain ⟨p, hp, hv⟩ := key P hfix m (by rw [hm, hj, pow_mul, hP0, one_pow])
    refine ⟨p, Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩), hp⟩
    have := congrFun (hN p hv) i
    simpa using this
  have hc2 : ((Fintype.piFinset fun _ : SiegelZilberPink.SymplecticIndex g => Finset.univ.filter fun x : ZMod m => N • x = 0).card : ℕ∞) ≤ Y := by
    have : (Fintype.piFinset fun _ : SiegelZilberPink.SymplecticIndex g => Finset.univ.filter fun x : ZMod m => N • x = 0).card ≤
        N ^ Fintype.card (SiegelZilberPink.SymplecticIndex g) := by
      rw [Fintype.card_piFinset, ← Finset.card_univ]
      refine Finset.prod_le_pow_card _ _ _ fun _ _ => ?_
      convert IsAddCyclic.card_nsmul_eq_zero_le (α := ZMod m) hN0 using 2
    exact_mod_cast this.trans ((Nat.pow_le_pow_left hNX _).trans hXY)
  have h1 : {P : AbelianUniformBounds.Geo A | IsOfFinOrder P ∧ ∀ s : AbelianUniformBounds.Gal K, (∀ x, AbelianUniformBounds.IsCM x → s x = x) → AbelianUniformBounds.act s P = P}.encard
      ≤ Y :=
    (Set.encard_le_encard hS).trans ((Set.encard_image_le _ _).trans (by rw [Set.encard_coe_eq_coe_finsetCard]; exact hc2))
  refine ⟨h1, le_trans ?_ h1⟩
  have hinj : Set.InjOn (fun P : A.Point (RingHom.id K) => AbelianUniformBounds.P.TorsionTransfer.pr K ≫ P) {P | IsOfFinOrder P} :=
    fun _ _ _ _ h => AbelianUniformBounds.P.TorsionTransfer.geometricPoint_comp_injective h
  rw [← hinj.encard_image]
  refine Set.encard_le_encard ?_
  rintro _ ⟨P, hP, rfl⟩
  exact ⟨AbelianUniformBounds.P.TorsionTransfer.isOfFinOrder_geometricPoint P hP, fun s _ => AbelianUniformBounds.P.TorsionTransfer.galoisAct_rationalPoint s P⟩
