import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.ResidualForms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Flags
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.CoordinateSigns
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles
open Charts Function Matrix

variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {X : R.SliceRing p D.d} [X.Principal] {L B : D.Layer} {Q : Finset D.Probe} {y : D.Pt X}

namespace BundleAsymmetry
variable {O n m : Type} [CommRing O] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
theorem proj {Y : Matrix n m O} (h : ∃ D : Matrix m n O, D * Y = 1) : ∃ E : Matrix n n O, E * E = E ∧
    ∀ {A : Type} [CommRing A] (f : O →+* A) v, v ∈ colSpan (Y.map f) ↔ E.map f *ᵥ v = v := by
  obtain ⟨D, h⟩ := h
  have e : Y * D * Y = Y := by rw [Matrix.mul_assoc, h, Matrix.mul_one]
  exact ⟨Y * D, by rw [← Matrix.mul_assoc, e], fun f v => ⟨by rintro ⟨x, rfl⟩; rw [mulVecLin_apply, mulVec_mulVec, ← Matrix.map_mul, e],
    fun h => ⟨D.map f *ᵥ v, by simpa using h⟩⟩⟩

theorem proj_inf {k} {U V : Matrix n m O} {Y : Matrix n (Fin k) O} (u : ∃ D : Matrix m n O, D * U = 1) (v : ∃ D : Matrix m n O, D * V = 1)
    (y : ∃ D : Matrix (Fin k) n O, D * Y = 1) (s : colSpan U ⊔ colSpan V = colSpan Y) : ∃ E : Matrix n n O, E * E = E ∧
    ∀ {A : Type} [CommRing A] (f : O →+* A) v, v ∈ colSpan (U.map f) ⊓ colSpan (V.map f) ↔ E.map f *ᵥ v = v := by
  obtain ⟨P, PP, hP⟩ := proj u
  obtain ⟨Q, QQ, hQ⟩ := proj v
  obtain ⟨S, SS, hS⟩ := proj y
  have p (v) : v ∈ colSpan U ↔ P *ᵥ v = v := hP (.id O) v
  have q (v) : v ∈ colSpan V ↔ Q *ᵥ v = v := hQ (.id O) v
  have r (v) : v ∈ colSpan U ⊔ colSpan V ↔ S *ᵥ v = v := s ▸ hS (.id O) v
  have SP : S * P = P := ext_iff_mulVec.2 fun v => by rw [← mulVec_mulVec, ← r]; exact Submodule.mem_sup_left (by simp [p, PP])
  have SQ : S * Q = Q := ext_iff_mulVec.2 fun v => by rw [← mulVec_mulVec, ← r]; exact Submodule.mem_sup_right (by simp [q, QQ])
  obtain ⟨a, Pa, Qa⟩ : ∃ a : Matrix n n O, P * a = a ∧ Q * (a - S) = a - S := by
    choose a ha b hb e using fun j => Submodule.mem_sup.1 ((r (S · j)).2 (funext fun i => congrFun₂ SS i j))
    exact ⟨(of a)ᵀ, Matrix.ext fun i j => congrFun ((p _).1 (ha j)) i, Matrix.ext fun i j => congrFun ((q (a j - (S · j))).1 (by rw [← e]; simpa using hb j)) i⟩
  rw [mul_sub, sub_eq_iff_eq_add] at Qa
  let E := P - a * (P - Q)
  have PE : P * E = E := by simp only [E, mul_sub, ← mul_assoc, PP, Pa]
  have QE : Q * E = E := by simp only [E]; rw [mul_sub, ← mul_assoc, Qa]; simp only [mul_sub, add_mul, sub_mul, mul_assoc, SP, SQ, QQ]; abel
  refine ⟨E, by change (P - a * (P - Q)) * E = E; simp [sub_mul, mul_assoc, PE, QE], fun f v => ((hP f v).and (hQ f v)).trans ⟨fun h => ?_, fun h => ?_⟩⟩
  · simp only [E, Matrix.map_sub f (map_sub f), Matrix.map_mul, sub_mulVec, ← mulVec_mulVec, h, sub_self, mulVec_zero, sub_zero]
  · rw [← h]; simp only [mulVec_mulVec, ← Matrix.map_mul, PE, QE, and_self]

theorem projector {A k : Type} [CommRing A] [CA.IsCNL A] [Algebra A O] [Field k] [Algebra A k] [Algebra O k] [IsScalarTower A O k]
    (_ : IsLocalHom (algebraMap O k)) {K : LimitField p} (ρ : MatRep K.toSubgroup n A) {E : ImagQuad p} {Q : m → Marked p} (ℓ : m → n → A)
    (l : (ρ.base O).Lined A E (pPlaces p) E.ConjugatePlaces Q (algebraMap A O ∘ ℓ ·))
    (h : ((ρ.base O).base k).IsBundlePoint A (pPlaces p) Q fun i => algebraMap O k ∘ algebraMap A O ∘ ℓ i) (b) :
    ∃ E : Matrix (m ⊕ m) (m ⊕ m) O, E * E = E ∧ ∀ (C : Type) [CommRing C] [IsLocalRing C] [Algebra A C] (f : O →ₐ[A] C) v,
      v ∈ (ρ.base C).lineSpace A (pPlaces p) (cond b ∅ (pPlaces p)) Q (algebraMap A C ∘ ℓ ·) ↔ E.map f *ᵥ v = v := by
  suffices ∃ E : Matrix (m ⊕ m) (m ⊕ m) O, E * E = E ∧ ∀ (C : Type) [CommRing C] [Algebra A C] [Algebra O C] [IsScalarTower A O C] v,
      v ∈ ((ρ.base O).base C).lineSpace A (pPlaces p) (cond b ∅ (pPlaces p)) Q (algebraMap O C ∘ algebraMap A O ∘ ℓ ·) ↔ E.map (algebraMap O C) *ᵥ v = v by
    refine this.imp fun E h => ⟨h.1, fun C _ _ _ f v => ?_⟩
    let _ := f.toRingHom.toAlgebra
    have := IsScalarTower.of_algHom f
    refine Iff.trans ?_ (h.2 C v)
    simp only [show (ρ.base O).base C = ρ.base C by ext; exact f.commutes _, comp_def, ← IsScalarTower.algebraMap_apply]
  obtain ⟨_, Y, -, y, eY, bY⟩ := Bundle.local_Y l h
  cases b; swap
  · exact (proj y).imp fun E h => ⟨h.1, fun C _ _ _ _ v => by rw [cond_true, bY, h.2]⟩
  obtain ⟨U, u, -, -, eU, bU⟩ := Bundle.local_L l h
  obtain ⟨V, v, -, -, eV, bV⟩ := Bundle.local_L ⟨l.odd, Bundle.isBalanced_star l, l.rep, l.new, l.line⟩ h
  refine (proj_inf u v y (by rw [← eU, ← eV, ← eY, Bundle.local_sup l h (Bundle.isBalanced_star l)])).imp fun P e => ⟨e.1, fun C _ _ _ _ v => ?_⟩
  rw [← e.2, ← bU, ← bV]
  refine ⟨fun ⟨c, h, e⟩ => ⟨⟨c, ⟨h.1, fun z m => h.2 z m.1⟩, e⟩, c, ⟨h.1, fun z m => h.2 z m.1⟩, e⟩, fun ⟨⟨c, hc, e⟩, d, hd, e'⟩ => ⟨c, ⟨hc.1, fun z m => ?_⟩, e⟩⟩
  obtain n | n := em' (z ∈ E.P)
  · exact hc.2 z ⟨m, n⟩
  have s := (LinearMap.map_sub _ c d).trans (sub_eq_zero.2 (e.trans e'.symm))
  have mv (g) (x) : ((ρ.base O).base C).lin g x = mvec (ρ.base O g) x := funext fun _ => Finset.sum_congr rfl fun _ _ => (Algebra.smul_def _ _).symm
  have cd := Submodule.sub_mem _ hc.1 hd.1
  obtain ⟨x, hx⟩ := Bundle.local_injective l h C (h := c - d) ⟨fun a b => (cd.mul a b).trans (congrArg _ (mv _ _)), cd.cont, cd.unr⟩
    (fun i => by simp only [Algebra.smul_def]; exact congrFun s (.inl i)) fun i => by simp only [Algebra.smul_def]; exact congrFun s (.inr i)
  obtain ⟨y, hy⟩ := hd.2 z (by simpa using n)
  exact ⟨x + y, fun g hg => by rw [map_add, add_sub_add_comm, ← hy g hg, mv, ← hx, Pi.sub_apply, sub_add_cancel]⟩

open R.Setting R.Red in
theorem relabel {A κ : Type} [CommRing A] [CA.IsCNL A] [Field κ] [Algebra A κ] [CharP κ p] {ρ : MatRep D.GK (ZMod p) κ} (H : Ctx y A ρ) (s : B.Splits Q)
    (key : ∀ δ, Pres A Q B ρ δ → ∃ ε, (∀ q, ∃ b, ∀ a, δ b q a = ε) ∧ ∃ q, (∀ a, δ false q a = ε) ∧ ∃ a, δ true q a = ε)
    (j : R.Relabel D) (d : (⊤ : D.Layer).Places Q → ℤˣ) (e : ℤˣ)
    (pr : ∀ v, j.equiv B Q κ v ∈ (up B ρ).lineSpace A (pPlaces p) ∅ (marksL B Q) (layerRows B Q ρ) →
      j.equiv B Q κ (move (cPl B Q) (fun z => ((d (under le_top z) : ℤ) : κ)) e v) ∈ (up B ρ).lineSpace A (pPlaces p) ∅ (marksL B Q) (layerRows B Q ρ)) :
    e = 1 ∧ ∃ d₀, ∀ z, d z = d₀ := by
  let π (b) (q : Q) := j.fibre ⊤ (cond b (.inr q) (.inl q))
  obtain ⟨ε, all, q, h, a, k⟩ := key (fun b q a => cond b e 1 * d (q, π b q a)) fun h hh => by
    let v (b) (z : B.Places Q) := co ⊤ ρ b z.1 (Layer.lift ⊤ ((π b z.1).symm (Layer.res le_top z.2))) h
    have c (b) (z : B.Places Q) := have m := R.Moduli.φ_mem s _ z.1.2; (coord_restrict₂ m b (B.lift z.2) h).trans
      (H.co_congr ((le_top : B ≤ ⊤) m) hh b ((congrArg (Layer.res le_top) (B.toGal_lift z.2)).trans (Layer.toGal_lift _ _).symm))
    obtain ⟨k, m, eq⟩ := pr (Sum.elim (fun z => j.sgn (.inl z.1) • v false z) fun z => j.sgn (.inr z.1) • v true z)
      ⟨rs B h, ⟨restrict_mem_levelCocycles hh, fun _ => False.elim⟩, by
        refine funext (Sum.rec (fun z => (c false z).trans ?_) fun z => (c true z).trans ?_) <;> simp [v, π, smul_smul, j.res_fibre]⟩
    refine ⟨k, m.1, Bool.rec (fun q g => (congrFun eq (.inl (q, g))).trans ?_) fun q g => (congrFun eq (.inr (q, g))).trans ?_⟩ <;>
      by_cases o : e = 1 <;> simp [flipPerm, flipCoef, o, v, π, smul_smul, mul_smul_comm, j.res_fibre, cGal_top]
  obtain rfl : e = 1 := by simpa using k.trans (h ((π false q).symm (π true q a))).symm
  exact ⟨rfl, ε, fun z => (all z.1).elim fun b h => by simpa using h ((π b z.1).symm z.2)⟩
end BundleAsymmetry

attribute [local instance] R.Moduli.isCompleteNoetherianLocal_iwasawa

theorem exists_projector (hQ : B.Sufficient y Q) (b) : ∃ E : Matrix _ _ (Localization.AtPrime y.asIdeal), E * E = E ∧
    ∀ (A : Type) [CommRing A] [IsLocalRing A] [Algebra (Iwasawa X.Λbar D.Γ) A] (f : Localization.AtPrime y.asIdeal →ₐ[Iwasawa X.Λbar D.Γ] A) v,
      v ∈ trueFlag X B Q A b ↔ E.map f *ᵥ v = v := 
  BundleAsymmetry.projector (O := Localization.AtPrime y.asIdeal) (k := y.asIdeal.ResidueField) (inferInstanceAs (IsLocalHom (IsLocalRing.residue _))) (K := B.U)
    (R.Red.up B (D.VΓ X)) (R.Red.layerRows B Q (D.VΓ X)) (hQ.lined D.K_le_E) (hQ.isBundlePoint (R := Localization.AtPrime y.asIdeal)) b

theorem exists_fibre_stabiliser_scalar (hB : B.IsAnticyclotomic₂) (hQ : B.Sufficient y Q) (hL : L ≤ B) (hs : L.Splits Q) (j : R.Relabel D) (n : ℕ) :
    ∃ Q', Q ⊆ Q' ∧ n ≤ Q'.card ∧ L.Splits Q' ∧ B.Sufficient y Q' ∧ ∀ (d : (⊤ : D.Layer).Places Q' → ℤˣ) (e : ℤˣ),
      (∀ v, j.equiv B Q' _ v ∈ trueFlag X B Q' y.asIdeal.ResidueField true →
        j.equiv B Q' _ (move (cPl B Q') (fun z => ((d (under le_top z) : ℤ) : y.asIdeal.ResidueField)) e v) ∈
          trueFlag X B Q' y.asIdeal.ResidueField true) → e = 1 ∧ ∃ d₀, ∀ z, d z = d₀ := by
  have : CharP y.asIdeal.ResidueField p :=
    CharP.of_ringHom_of_ne_zero (algebraMap (Iwasawa X.Λbar D.Γ) _) p (Fact.out : p.Prime).ne_zero
  have H : BundleAsymmetry.Ctx y (Iwasawa X.Λbar D.Γ) ((D.VΓ X).base y.asIdeal.ResidueField) := open R R.Setting R.Moduli in
    ⟨hQ.inU, near_self y, (VΓ_isRep subset_rfl).base _, (rowFixed_VΓ D X).map _, fun s => ArtinSoluble.Bundle.lined_base (s.lined D.K_le_E) y.asIdeal.ResidueField,
      fun s => s.isBundlePoint_field _ fun _ => Ideal.algebraMap_residueField_eq_zero.1⟩
  obtain ⟨Q', a, b, c, s, k⟩ := H.main hQ hL hs n
  exact ⟨Q', a, b, c, s, BundleAsymmetry.relabel H s.splits k j⟩

end ArtinSoluble.L.LagrangianBundles
