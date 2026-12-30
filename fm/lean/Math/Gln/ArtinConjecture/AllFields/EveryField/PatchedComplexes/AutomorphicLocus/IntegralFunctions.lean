import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.EigenvectorBaseChange
noncomputable section
namespace ArtinAllFields.EF.Sh.AutomorphicLocus
open CategoryTheory
open RankInduction₂ (Vec)
variable {R H Λ k k' : Type} [CommRing R] [CommRing H] [CommRing Λ] [Field k] [Field k'] {Y : ArtinAllFields.OperatorCalculus.Cx R} {j : ℤ}

def homotopyCentralizer (h : Y ⟶ Y) : Subalgebra R (End Y) where
  carrier := {f | ArtinAllFields.OperatorCalculus.Htpy (f.asHom ≫ h) (h ≫ f.asHom)}
  mul_mem' {f g} a b := ⟨(a.some.compLeft g).trans (b.some.compRight f)⟩
  add_mem' a b := ⟨(Homotopy.ofEq (Preadditive.add_comp ..)).trans ((a.some.add b.some).trans (.ofEq (Preadditive.comp_add ..).symm))⟩
  algebraMap_mem' r := ⟨.ofEq (Algebra.commutes (A := End Y) r h).symm⟩

theorem mem_cent_symm {f h : Y ⟶ Y} (m : End.of f ∈ homotopyCentralizer h) : End.of h ∈ homotopyCentralizer f := ⟨(Nonempty.some m).symm⟩

theorem mem_cent_of_mem_subring_closure {E : Type*} [Ring E] {a : E → (Y ⟶ Y)} (hom : ∃ f : E →+* End Y, ⇑f = a) {s : Set E} {T} (m : T ∈ Subring.closure s) {h}
    (k : ∀ T ∈ s, End.of (a T) ∈ homotopyCentralizer h) : End.of (a T) ∈ homotopyCentralizer h := by
  obtain ⟨f, rfl⟩ := hom
  exact (Subring.closure_le (t := (homotopyCentralizer h).toSubring.comap f)).2 k m

theorem linearCombination_mem_cent {E : Type*} {a : E → (Y ⟶ Y)} {e : E →₀ R} {h} (k : ∀ T ∈ e.support, End.of (a T) ∈ homotopyCentralizer h) : End.of (Finsupp.linearCombination R a e) ∈ homotopyCentralizer h :=
  (homotopyCentralizer h).sum_mem (t := e.support) fun T m => (homotopyCentralizer h).smul_mem (k T m) (e T)

theorem mem_cent_of_eq_smul_id {f h : Y ⟶ Y} {r : R} (e : f = r • 𝟙 _) : End.of f ∈ homotopyCentralizer h := ⟨.ofEq (show f ≫ h = h ≫ f by simp [e])⟩

theorem eig_of_comm {c : Vec Y j} {e h} (pr : c.IsProj e) (m : End.of e ∈ homotopyCentralizer h) :
    (∀ y, (Y.d j (j + 1)).hom y = 0 → c.ℓ ((h.f j).hom y) = c.val h * c.ℓ y) ∧ ∀ f, c.val (h ≫ f) = c.val h * c.val f ∧ c.val (f ≫ h) = c.val h * c.val f := by
  obtain ⟨H⟩ : ArtinAllFields.OperatorCalculus.Htpy (e ≫ h) (h ≫ e) := m
  have key (f : Y ⟶ Y) (y) (z : (Y.d j (j + 1)).hom y = 0) : c.ℓ y * c.val (h ≫ f) = c.ℓ ((h.f j).hom y) * c.val f := by
    have z' : (Y.d j (j + 1)).hom ((h.f j).hom y) = 0 := (congrArg (·.hom y) (h.comm j (j + 1))).trans (by simp [z])
    refine (RankInduction₂.InductionComplexes.proj_pair pr z (RankInduction₂.InductionComplexes.cocyc c (h ≫ f))).symm.trans (.trans ?_ (RankInduction₂.InductionComplexes.proj_pair pr z' (RankInduction₂.InductionComplexes.cocyc c f)))
    have co (x) : c.ℓ ((Y.d (j - 1) j).hom x) = 0 := LinearMap.congr_fun c.cocyc x
    have G := H.compRight f
    have := G.comm j
    rw [dNext_eq (i' := j + 1) _ rfl, prevD_eq (j' := j - 1) _ (by simp)] at this
    simpa [z, co] using congrArg (fun f => c.ℓ (f.hom y)) this
  have eig (y) (z : (Y.d j (j + 1)).hom y = 0) : c.ℓ ((h.f j).hom y) = c.val h * c.ℓ y := by simpa [Vec.val, c.one, mul_comm] using (key (𝟙 _) y z).symm
  exact ⟨eig, fun f => ⟨by simpa [Vec.val, c.one] using key f _ c.cyc, eig _ (RankInduction₂.InductionComplexes.cyc c f)⟩⟩

def Den (h : R →+* H) (𝔮 : Ideal R) : Prop := ∀ x, ∃ a, ∃ b ∉ 𝔮, h b * x = h a

variable {h : R →+* H} {𝔮 : Ideal R}

theorem Den.field (d : Den h 𝔮) (g : R →+* k) (le : ∀ a, h a = 0 → g a = 0) (ne : ∀ a, g a = 0 → a ∈ 𝔮) : ∃ G : H →+* k, ∀ a, G (h a) = g a := by
  choose a b n e using d
  replace n (x) := mt (ne _) (n x)
  obtain ⟨F, hF⟩ : ∃ F : H → k, ∀ x a b, h b * x = h a → g b * F x = g a := ⟨fun x => g (a x) / g (b x), fun x a' b' k => by
    rw [mul_div_assoc', div_eq_iff (n x)]
    simpa [sub_eq_zero] using le (b' * a x - a' * b x) (by simp [← e, ← k]; ring)⟩
  have base (a) : F (h a) = g a := by simpa using hF (h a) a 1
  have s (x) := hF x _ _ (e x)
  refine ⟨.mk' ⟨⟨F, by simpa using base 1⟩, fun x y => ?_⟩ fun x y => ?_, base⟩ <;> refine mul_left_cancel₀ (a := g (b x * b y)) (by simp [n]) ?_
  · exact (hF _ (a x * a y) _ (by simp [← e]; ring)).trans (by simp [← s]; ring)
  · exact (hF _ (a x * b y + a y * b x) _ (by simp [← e]; ring)).trans (by simp [← s]; ring)

theorem Den.normal [IsDomain Λ] [IsIntegrallyClosed Λ] (d : Den h 𝔮) (int : h.IsIntegral) (g : R →+* Λ) (le : ∀ a, h a = 0 → g a = 0) (ne : ∀ a, g a = 0 → a ∈ 𝔮) :
    ∃ G : H →+* Λ, ∀ a, G (h a) = g a := by
  obtain ⟨F, e⟩ := d.field ((algebraMap Λ (FractionRing Λ)).comp g) (by simpa) (by simpa)
  choose G hG using fun x => (IsIntegrallyClosed.isIntegral_iff (R := Λ) (x := F x)).1 <| by
    obtain ⟨P, m, z⟩ := int x
    exact ⟨P.map g, m.map g, by rw [Polynomial.eval₂_map, ← RingHom.ext (f := F.comp h) e, ← Polynomial.hom_eval₂, z, map_zero]⟩
  refine ⟨.mk' ⟨⟨G, ?_⟩, fun _ _ => ?_⟩ fun _ _ => ?_, fun a => (?_ : G _ = _)⟩ <;> apply IsFractionRing.injective Λ (FractionRing Λ) <;> simp [hG, e]

theorem exists_frac [𝔮.IsPrime] (g : R →+* k) (ker : ∀ a, g a = 0 ↔ a ∈ 𝔮) : ∃ φ : FractionRing (R ⧸ 𝔮) →+* k, ∀ a, φ (algebraMap _ _ (Ideal.Quotient.mk 𝔮 a)) = g a :=
  ⟨_, fun _ => IsFractionRing.lift_algebraMap (RingHom.lift_injective_of_ker_le_ideal 𝔮 (fun a => (ker a).2) fun a => (ker a).1) _⟩

theorem exists_common (g : R →+* k) (g' : R →+* k') (ker : ∀ a, g' a = 0 ↔ a ∈ RingHom.ker g) :
    ∃ (K : Type) (_ : Field K) (i : k →+* K) (i' : k' →+* K), ∀ a, i (g a) = i' (g' a) := by
  have := RingHom.ker_isPrime g
  obtain ⟨Q, _, q, ⟨φ, e⟩, φ', e'⟩ : ∃ (Q : Type) (_ : Field Q) (q : R → Q), (∃ φ : Q →+* k, ∀ a, φ (q a) = g a) ∧ ∃ φ : Q →+* k', ∀ a, φ (q a) = g' a :=
    ⟨FractionRing (R ⧸ RingHom.ker g), inferInstance, _, exists_frac g fun _ => .rfl, exists_frac g' ker⟩
  algebraize [φ, φ']
  obtain ⟨I, _⟩ := Ideal.exists_maximal (TensorProduct Q k k')
  let f := (Ideal.Quotient.mkₐ Q I).comp Algebra.TensorProduct.includeRight
  exact ⟨_ ⧸ I, Ideal.Quotient.field I, (Ideal.Quotient.mk I).comp (algebraMap k _), f.toRingHom, fun a => e a ▸ e' a ▸ (f.commutes _).symm⟩

theorem exists_field (𝔮 : Ideal R) [𝔮.IsPrime] : ∃ (K : Type) (_ : Field K) (q : R →+* K), ∀ x, q x = 0 ↔ x ∈ 𝔮 :=
  ⟨𝔮.ResidueField, inferInstance, algebraMap _ _, fun _ => Ideal.algebraMap_residueField_eq_zero⟩

theorem exists_integral {E : Type*} [Ring E] (g : R →+* k) (θ : E →+* k) (int : ∀ T, g.IsIntegralElem (θ T)) :
    ∃ (H : Type) (_ : CommRing H) (_ : IsDomain H) (h : R →+* H) (t : E →+* H) (ω : H →+* k), h.IsIntegral ∧ Function.Injective ω ∧ (∀ a, ω (h a) = g a) ∧ ∀ T, ω (t T) = θ T :=
  letI := g.toAlgebra
  ⟨integralClosure R k, inferInstance, inferInstance, algebraMap _ _, θ.codRestrict (integralClosure R k) int, algebraMap _ _, integralClosure.isIntegral,
    Subtype.val_injective, fun _ => rfl, fun _ => rfl⟩

end ArtinAllFields.EF.Sh.AutomorphicLocus
