import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.GradedReduction
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.EndOperators
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.FrameConstruction
open Ch ArtinAllFields.Cx
open scoped CategoryTheory ArtinAllFields.CyclicPatchedModules
open CyclicPatchedModules (mat Cap capDeg ParameterIdeal spanPSupIU)
variable {p n q r : ℕ} [Fact p.Prime] {K A R R' : Type} [Field K] [NumberField K] [CommRing A] [Algebra ℤ_[p] A] [CommRing R] [Algebra ℤ_[p] R]
  [CommRing R'] [Algebra ℤ_[p] R'] {X : Side p K} {S T : Set (Pl K)} {la : (Af K)ˣ → A}
  {𝔟 𝔟' : Ideal A} {φ : A →+* R} {φ' : A →+* R'} {κ : X.KroneckerData A} {κ' : X.KroneckerData R}

theorem exists_deriv [NeZero q] (cy : IsCyc R q) (su : Function.Surjective φ) (ke : RingHom.ker φ = 𝔟) {Δ : A →+* Cyc R q} (h : ∀ x, Cyc.aug R q (Δ x) = φ x) :
    ∃ D : Derivation ℤ A (A ⧸ 𝔟), ∀ x y, D x = Ideal.Quotient.mk 𝔟 y ↔ ∃ t, Δ x = algebraMap R _ (φ x) + per R q 0 * t ∧ Cyc.aug R q t = φ y := by
  choose t ht using fun x => taylor (Δ x)
  simp only [h] at ht
  choose c hc using fun x => su (Cyc.aug R q (t x))
  have k (x y) : Ideal.Quotient.mk 𝔟 (c x) = Ideal.Quotient.mk 𝔟 y ↔ ∃ t, Δ x = algebraMap R _ (φ x) + per R q 0 * t ∧ Cyc.aug R q t = φ y := by
    rw [Ideal.Quotient.eq, ← ke, RingHom.sub_mem_ker_iff, hc]
    refine ⟨fun e => ⟨_, ht x, e⟩, fun ⟨s, a, b⟩ => ?_⟩
    obtain ⟨z, e⟩ := cy.exact (k := 0) (x := t x - s) (by rw [smul_eq_mul]; linear_combination a - ht x)
    rw [← b, ← sub_eq_zero, ← map_sub, e, smul_eq_mul, map_mul, cy.aug_per, zero_mul]
  have add (x y) := (k (x + y) (c x + c y)).2 ⟨t x + t y, by simp only [map_add]; simp only [ht]; ring, by simp only [map_add, hc]⟩
  have mul (x y) := (k (x * y) (x * c y + y * c x)).2 ⟨Δ x * t y + algebraMap R _ (φ y) * t x, by simp only [map_mul]; simp only [ht]; ring,
    by simp only [map_add, map_mul, hc, h, AlgHom.commutes, Algebra.algebraMap_self_apply]⟩
  exact ⟨.mk' (AddMonoidHom.mk' (fun x => Ideal.Quotient.mk 𝔟 (c x)) add).toIntLinearMap mul, k⟩

section
variable {N : ℕ} {W W' : Type} [AddCommGroup W] [Module A W] [AddCommGroup W'] [Module R W'] {Ψ : OrdinaryCoefficientSystem N K A W} {Ψ' : OrdinaryCoefficientSystem N K R W'} {C : CyclicPatchedModules.Cx A}

structure Twisted (S : Set (Pl K)) (κ' : X.KroneckerData R) (θ : (Af K)ˣ →* Aˣ) (o : Ops K C) (a : Red Ψ'.Ch 𝔟 φ C) : Prop where
  cls : IsClassFn S θ
  zeta : ∀ {T la}, IsLev p T → S ⊆ T → IsClassFn T la → Rep a a 0 (mat (o.Z T la)) (X.zeta T (kernel κ' N N) (fun x => φ (la x * θ x)) Ψ')
  hecke : ∀ {v}, v ∉ S → ∀ i, Rep a a 0 (mat (o.T v i)) fun x => φ (θ (unif v)) ^ i • hecke v i Ψ' x

variable {θ : (Af K)ˣ →* Aˣ} {o : Ops K C}

theorem cls_mul (h : IsClassFn S θ) (le : S ⊆ T) (cl : IsClassFn T la) : IsClassFn T fun x => la x * θ x := cls_map₂ cl (cls_mono h le) fun a b => a * b.val

theorem Twisted.zeta' {a : Red Ψ'.Ch 𝔟 φ C} (h : Twisted S κ' θ o a) (lev : IsLev p T) (le : S ⊆ T) (cl : IsClassFn T la) (la' : (Af K)ˣ → R)
    (e : ∀ x, φ (la x * θ x) = la' x) : Rep a a 0 (mat (o.Z T la)) (X.zeta T (kernel κ' N N) la' Ψ') := by simpa only [e] using h.zeta lev le cl

theorem exists_twisted (h : Ord X S Ψ) (pr : Module.Projective A Ψ.Ch) (κ : X.KroneckerData A) (cl : IsClassFn S θ) :
    ∃ (C : CyclicPatchedModules.Cx A) (o : Ops K C) (a : Red Ψ.Ch ⊥ (.id A) C), Twisted S κ θ o a := by
  obtain ⟨a, k⟩ := exists_self h.dg
  exact ⟨_, ⟨fun T la => h.dg.toHom h.dg (X.zeta T (kernel κ N N) (fun x => la x * θ x) Ψ), fun v i => h.dg.toHom h.dg ((θ (unif v) : A) ^ i • hecke v i Ψ)⟩, a, cl,
    fun lev le c => k _ ((h.mono lev le).hom κ (cls_mul cl le c)), fun {v} hv i => k ((θ (unif v) : A) ^ i • hecke v i Ψ) ((h.hom_hecke hv i).smul h.dg _)⟩

theorem Twisted.push {a : Red Ψ.Ch ⊥ (.id A) C} (h : Twisted S κ θ o a) {w : W →ₛₗ[φ] W'} (g : Good X S w Ψ Ψ') (k : IsKroneckerKernelImage φ κ κ') (ke : RingHom.ker φ = 𝔟) (fg : 𝔟.FG) :
    ∃ a' : Red Ψ'.Ch 𝔟 φ C, Over a a' (change w Ψ Ψ') ∧ Twisted S κ' θ o a' := by
  obtain ⟨a', ov⟩ := a.exists_over g.hom (ke ▸ g.good.2) g.tgt.dg fg
  exact ⟨a', ov, h.cls, fun lev le c => (h.zeta lev le c).push ov ov (g.zeta k lev le (cls_mul h.cls le c)), fun hv i => (h.hecke hv i).push ov ov fun x => by
    simp only [g.hecke hv, map_smulₛₗ, map_pow, RingHom.id_apply]⟩
end

variable (K A) in
structure Given where
  (E Y : CyclicPatchedModules.Cx A)
  oE : Ops K E
  oY : Ops K Y
  χ : (Af K)ˣ →* Aˣ
  b : Bool

structure Skel (G : Given K A) where
  W : CyclicPatchedModules.Cx A
  B : Bool → CyclicPatchedModules.Cx A
  incl : ∀ s, B s ⟶ W
  proj : W ⟶ G.Y
  oW : Ops K W
  oB : ∀ s, Ops K (B s)

variable {G : Given K A}

structure Model (k : Skel G) (𝔟 : Ideal A) (φ : A →+* R) (κ : X.KroneckerData R) (H : Hyp n R X S) (δ : (Af K)ˣ →* Rˣ) where
  E : Red H.low.Ch 𝔟 φ G.E
  Y : Red (H.high δ {G.b}).Ch 𝔟 φ G.Y
  W : Red (H.high δ .univ).Ch 𝔟 φ k.W
  B : ∀ s, Red (H.edge δ (s == G.b)).Ch 𝔟 φ (k.B s)
  ok : H.Ok δ
  incl : ∀ s, Rep (B s) W 0 (mat (k.incl s)) (endIn H δ _)
  proj : Rep W Y 0 (mat k.proj) (inc _ _)
  tE : Twisted S κ (G.χ / eps p .univ A) G.oE E
  tY : Twisted S κ G.χ G.oY Y
  tW : Twisted S κ G.χ k.oW W
  tB : ∀ s, Twisted S κ G.χ (k.oB s) (B s)

variable {k : Skel G} {H : Hyp n A X S} {H' : Hyp n R X S} {δ : (Af K)ˣ →* Aˣ} {δ' : (Af K)ˣ →* Rˣ} {w : H.W →ₛₗ[φ] H'.W}

structure Model.Above (m : Model k ⊥ (.id A) κ H δ) (m' : Model k 𝔟 φ κ' H' δ') (w : H.W →ₛₗ[φ] H'.W) : Prop where
  E : Over m.E m'.E (change w _ _)
  Y : Over m.Y m'.Y (change w _ _)
  W : Over m.W m'.W (change w _ _)
  B : ∀ s, Over (m.B s) (m'.B s) (change w _ _)

theorem exists_model (Q : Quo H H' δ δ' w) {E : Red H.low.Ch ⊥ (.id A) G.E} {Y : Red (H.high δ {G.b}).Ch ⊥ (.id A) G.Y}
    (tE : Twisted S κ (G.χ / eps p .univ A) G.oE E) (tY : Twisted S κ G.χ G.oY Y) : ∃ (k : Skel G) (m : Model k ⊥ (.id A) κ H δ), m.E = E ∧ m.Y = Y := by
  obtain ⟨CW, oW, W, tW⟩ := exists_twisted (ord_high Q.src .univ) (Q.goodHigh _).good.1 κ tY.cls
  choose CB oB B tB using fun s => exists_twisted (ord_edge Q.src (s == G.b)) (Q.goodEdge _).good.1 κ tY.cls
  choose i hi using fun s => (B s).exists_hom W (endIn H δ _)
  obtain ⟨π, hπ⟩ := W.exists_hom Y (inc _ _)
  exact ⟨⟨CW, CB, i, π, oW, oB⟩, ⟨E, Y, W, B, Q.src, fun s => hi s (comm_endIn Q.src _).hom, hπ (comm_res Q.src (Set.subset_univ _)).hom, tE, tY, tW, tB⟩, rfl, rfl⟩

theorem Model.push (m : Model k ⊥ (.id A) κ H δ) (Q : Quo H H' δ δ' w) (e : IsKroneckerKernelImage φ κ κ') (ke : RingHom.ker φ = 𝔟) (fg : 𝔟.FG) :
    ∃ m' : Model k 𝔟 φ κ' H' δ', m.Above m' w := by
  obtain ⟨E, oE, tE⟩ := m.tE.push Q.goodLow e ke fg
  obtain ⟨Y, oY, tY⟩ := m.tY.push (Q.goodHigh _) e ke fg
  obtain ⟨W, oW, tW⟩ := m.tW.push (Q.goodHigh _) e ke fg
  choose B oB tB using fun s => (m.tB s).push (Q.goodEdge _) e ke fg
  exact ⟨⟨E, Y, W, B, Q.tgt, fun s => (m.incl s).push (oB s) oW (Q.endIn _), m.proj.push oW oY (Q.res (Set.subset_univ _)), tE, tY, tW, tB⟩, oE, oY, oW, oB⟩

theorem Model.isSplit (m : Model k ⊥ (.id A) κ H δ) (pr : Module.Projective A (H.high δ {G.b}).Ch) : CyclicPatchedModules.IsSplit (k.incl false) k.proj := by
  obtain ⟨a, b, c⟩ := m.ok.exact_end (false == G.b)
  rw [show (!(false == G.b)) = G.b by simp] at c
  exact (m.incl false).isSplit m.proj a.deg (comm_res m.ok (Set.subset_univ _)).hom.deg b c (X.exact_rel (End.allow_mono (Set.subset_univ _))).2.2.2.2

theorem div_val (χ θ : (Af K)ˣ →* Aˣ) (x) : ((χ / θ) x : A) = χ x * θ x⁻¹ := by rw [map_inv]; rfl

theorem inv_val (χ : (Af K)ˣ →* Aˣ) (x) : (χ x : A) * χ x⁻¹ = 1 := by rw [map_inv, Units.mul_inv]

theorem Model.letter (m : Model k 𝔟 φ κ' H' δ') (nil : IsNilpotent (p : A)) (cl : IsClassFn S la) (la' : (Af K)ˣ → R) (e : ∀ x, φ (la x) * eps p .univ R x⁻¹ = la' x) :
    Rep m.E m.E 0 (mat (G.oE.Z S fun x => la x * G.χ x⁻¹)) (X.zeta S (kernel κ' n n) la' H'.low) :=
  m.tE.zeta' m.ok.lev le_rfl (by simp only [map_inv]; exact cls_map₂ cl m.tY.cls fun a b => a * b⁻¹.val) _ fun x => by
    rw [← e, ← eps_map nil φ, ← map_mul, div_val, map_inv G.χ, ← mul_assoc, Units.inv_mul_cancel_right]

theorem Model.bd (m : Model k 𝔟 φ κ' H' δ') (nil : IsNilpotent (p : A)) (e : IsKroneckerKernelImage φ κ κ') (lev : IsLev p T) (le : S ⊆ T) (cl : IsClassFn T la) :
    Rep m.E m.E 0 (mat (G.oE.Z T (bdLetter κ T G.χ la))) (X.zeta T (kernel κ' n n) (bv T (fun x => φ (la x * G.χ x)) κ') H'.low) := by
  refine m.tE.zeta' lev le ?_ _ fun x => ?_
  · convert cls_map₂ (cls_eps X lev nil) (isClassFn_bval_of_isClassFn (χ := fun x => (G.χ x : A)) κ lev nil cl) fun a b => a.val * b using 2 with x
    rw [boundaryValue, ← mul_assoc, inv_val, one_mul]; rfl
  · have := (lin_one κ lev nil).smul (G.χ x : A) (cls_mul m.tY.cls le (cls_shift cl x))
    rw [bv, one_map e lev nil (cls_shift (cls_mul m.tY.cls le cl) x), ← eps_map nil φ, ← map_mul, div_val, bdLetter]
    simp only [map_mul G.χ, Units.val_mul, mul_left_comm (la _), this, smul_eq_mul]
    congr 1; ring

end ArtinAllFields.Zeta.FrameConstruction
