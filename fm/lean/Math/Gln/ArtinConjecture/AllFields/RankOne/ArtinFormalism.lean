import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRelations.ArtinAssemblyStatement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRelations.NormAssemblyStatement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.EulerProductFactorisation.FrobeniusValue
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.LimitKatzMeasure
namespace ArtinAllFields.RankOneForms.ArtinFormalism₄
open ArtinSoluble ArtinSoluble.Z ArtinAllFieldsProofs.Z.G NumberField
variable {p : ℕ} [Fact p.Prime]

theorem read (kr : HeadKatzRead (p := p)) (un : SUnique (p := p)) (std : StdOfBase (p := p)) (su : ExtensionOfBaseTotallyComplex (p := p)) (lv : ModulusIsLevel (p := p))
    (tr : MeasureGivesBoundedForm (p := p)) (ka : KatzMeasureTransport (p := p)) (B : Base p) [NumberField (fieldE B)] (hB : B.IsStd) (hC : GlobalClassFieldTheory) (hT : ArtinAllFieldsProofs.Z.Target)
    (π : Form) (S) (t : IsTriv π) (le : π.G ≤ B.E) (m : B.IsModulus false π.G S (B.P false))
    (K : IntermediateField ℚ Qb) [NumberField K] (e : π.K = K) (h : fieldE B ≤ K) (L) (eL : levelOf K S = L) :
    letI := algOf B h
    ∃ r Θ, IsRec K L r ∧ ArtinAllFieldsProofs.Z.IsLevel B.ι (fieldE B) (embE B) K L ∧ ArtinAllFieldsProofs.Z.IsKatz B.ι (fieldE B) (embE B) L Θ ∧
      ∀ f, IsFn K.fixingSubgroup S f → B.katz false π S f = ArtinAllFieldsProofs.Z.G.integ Θ (ArtinAllFieldsProofs.Z.G.pull r f) := by
  subst e eL
  letI := algOf B h
  have l := lv B π.K h S m
  obtain ⟨r, hr⟩ := hC.1 π.K (su B π.K le).2 (levelOf π.K S) l.1
  obtain ⟨Θ, k, -⟩ := (hT p B.ι _ _ (std B hB) π.K).1 _ l
  exact ⟨r, Θ, hr, l, k, kr un tr ka B hB hC hT π S t le m h r hr Θ k⟩

theorem norm : NormRelationReduction (p := p) := by
  intro pg li mi fu pc pe kr _ un nf std su lv tr ka ip di B hB hC hT π S t le m v hv φ hφ f hf
  have := nf B
  obtain ⟨h, tc⟩ := su B π.K le
  letI := algOf B h
  have m' := mi B _ S v m hv
  obtain ⟨w, vw, hw, e⟩ := li π.K S m.finS v hv
  obtain ⟨r, Θ, hr, l, k, a⟩ := read kr un std su lv tr ka B hB hC hT π _ t le m π.K rfl h _ rfl
  obtain ⟨r', Θ', hr', -, k', a'⟩ := read kr un std su lv tr ka B hB hC hT π _ t le m' π.K rfl h _ e
  obtain ⟨q, hq⟩ := pe π.K (levelOf π.K S) w
  obtain ⟨y, hy⟩ : ∃ y, ArtinAllFieldsProofs.Z.IsUnif π.K w y := by apply ArtinAllFieldsLemmas.UniformiserIdeleClass.exists_isUnif
  have g (L) (e : levelOf π.K (S ∪ primeOf π.K.fixingSubgroup v) = L) (r') (hr' : IsRec π.K L r')
      (q : ArtinAllFieldsProofs.Z.Gal π.K L →ₜ* ArtinAllFieldsProofs.Z.Gal π.K (levelOf π.K S)) (hq : ∀ y, q (ArtinAllFieldsProofs.Z.cls _ _ y) = ArtinAllFieldsProofs.Z.cls _ _ y) :
      ArtinAllFieldsProofs.Z.G.pull r f ∘ q = ArtinAllFieldsProofs.Z.G.pull r' f := by
    subst e
    exact funext (pg hC π.K tc S _ m.finS m'.finS Set.subset_union_left r r' hr hr' q hq f hf)
  replace g := g _ e r' hr' q hq
  have c := pc π.K S r hr f hf
  rw [a' f (hf.mono le_rfl Set.subset_union_left), ← g, ← ip _ _ _ q Θ' _ c,
    (hT p B.ι _ _ (std B hB) π.K).2.1 _ l w hw Θ Θ' k k' q hq y hy, di _ _ _ _ _ c,
    funext (fu π.K S m.finS r hr v hv φ hφ w vw y hy f hf), ← a f hf, ← a _ (hf.shift hφ.1)]
  simp [t.1, Form.H, t.2, Finset.sum_range_succ, Polynomial.coeff_one, sub_eq_add_neg]

theorem le_of_fix {K L : IntermediateField ℚ Qb} (h : L.fixingSubgroup ≤ K.fixingSubgroup) : K ≤ L :=
  ((IntermediateField.le_iff_le _ _).2 h).trans (InfiniteGalois.fixedField_fixingSubgroup L).le

theorem pick {A : Prop} {P : ℂ_[p] → Prop} (h : A → ∃ u, u ^ 4 = 1 ∧ P u) : ∃ u, u ^ 4 = 1 ∧ (A → P u) := by
  by_cases a : A
  exacts [(h a).imp fun _ h => ⟨h.1, fun _ => h.2⟩, ⟨1, one_pow _, fun h => (a h).elim⟩]

theorem artin : ArtinFormalismReduction (p := p) := by
  intro ac la ms pn kr _ un nf std su lv bc iv tr ka B hB hC hT G G₁ le le₁
  have := nf B
  by_cases ex : ∃ K K₁ : IntermediateField ℚ Qb, NumberField K ∧ NumberField K₁ ∧ K.fixingSubgroup = G ∧ K₁.fixingSubgroup = G₁
  swap
  · exact ⟨1, one_pow _, fun π π₁ _ _ _ _ a b => (ex ⟨π.K, π₁.K, inferInstance, inferInstance, a, b⟩).elim⟩
  obtain ⟨K, K₁, _, _, rfl, rfl⟩ := ex
  obtain ⟨h, tc⟩ := su B K le
  have h₁ := le_of_fix le₁
  letI := algOf B h
  letI := algOf B (h.trans h₁)
  letI : Algebra K K₁ := (IntermediateField.inclusion h₁).toRingHom.toAlgebra
  have : IsScalarTower (fieldE B) K K₁ := .of_algebraMap_eq fun _ => rfl
  obtain ⟨u, hu, Z⟩ := pick ((hT p B.ι _ _ (std B hB) K).2.2 K₁)
  refine ⟨u, hu, fun π π₁ S χ t t₁ e e₁ m hχ _ I _ α card hα ne => ?_⟩
  obtain ⟨r, Θ, hr, l, k, a⟩ := read kr un std su lv tr ka B hB hC hT π S t (e ▸ le) (e ▸ m) K
    ((le_of_fix e.ge).antisymm (le_of_fix e.le)) h _ rfl
  obtain ⟨r₁, Θ₁, hr₁, l₁, k₁, a₁⟩ := read kr un std su lv tr ka B hB hC hT π₁ S t₁ (e₁ ▸ le₁.trans le) (e₁ ▸ ms B _ _ S le₁ m) K₁
    ((le_of_fix e₁.ge).antisymm (le_of_fix e₁.le)) (h.trans h₁) _ (la K K₁ h₁ S m.finS)
  obtain ⟨N, hN, c⟩ := hC.2.1 K K₁ h₁ tc _ l.1 r r₁ hr hr₁
  obtain ⟨ab, ur, q, hq⟩ := ac K K₁ h₁ S m.finS r r₁ hr hr₁ N c I α card hα ne
  obtain ⟨x, cx, hx⟩ := bc K S r hr χ hχ
  have g : ArtinAllFieldsProofs.Z.G.pull r₁ χ = fun g => (x.comp N.toMonoidHom g : ℂ_[p]) :=
    funext fun g => ((hx _).trans (pn K K₁ h₁ S m.finS r r₁ hr hr₁ N c χ hχ.isFn g)).symm
  rw [a₁ χ (hχ.isFn.mono le₁ le_rfl), g, iv _ _ Θ₁ (x.comp N.toMonoidHom) (Continuous.comp cx N.continuous :), Z ab _ l ur Θ Θ₁ k k₁ N hN x cx,
    t.1, pow_one, ← finprod_comp_equiv q, finprod_eq_prod_of_fintype]
  refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
  have ch : IsChar K.fixingSubgroup S (χ * α i) := hχ.mul' (hα i).1
  obtain ⟨z, cz, hz⟩ := bc K S r hr _ ch
  rw [a _ ch.isFn, ← funext hz, iv _ _ _ _ cz]
  exact congrArg _ (MonoidHom.ext fun g => Units.ext ((congrArg₂ (· * ·) (hx g) (hq i g)).trans (hz g).symm))

end ArtinAllFields.RankOneForms.ArtinFormalism₄
