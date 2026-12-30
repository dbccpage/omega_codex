import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.PotentiallyCrystallineLift
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.ConjugateComponents
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.LiftingAtRepresentatives
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.IrreducibleFactors
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.TypeAndThorneRelation
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineLiftingRings.Dimension
section
open scoped Matrix Pointwise Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
open PolarisedDeformation (Pt V van IsGeometricallyIrreducibleSet quotientKrullDim Comp tn c1 eta)
open PolarisedDeformation.th2 (girr_points_of_irreducible_lifts conn_of_geometricallyIrreducible)
open TotallyRealModularity.SerreNebentypus (eQ eO dI)
noncomputable section
namespace TotallyRealModularity.H.t
variable {l n : ℕ} [Fact l.Prime] {E : Cf l} {H : Subgroup G} {ρb : Rep n (kl l)} {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R}

lemma comp_of_conn (fE : FiniteDimensional ℚ_[l] E) (g : LocalLiftingRing.Good l H) (u : IsUniv E H ρb R ρ) {S : Rep n (Ol l) → Prop}
    {I : Ideal R.R} (q : IsQuot H R ρ S I) {y x : Pt R} {σy σ : Rep n (Ol l)} (ly : σy ∈ Lifts H ρb)
    (py : IsPt H ρ (y : R.R →+* Ql l) σy) (px : IsPt H ρ (x : R.R →+* Ql l) σ) (c : Conn H S σy σ) : x ∈ Comp R I y := by
  have Q := BreuilKisin.deformationRing_hypotheses_holds
  obtain ⟨Z, z1, z2, z3, z4, z5⟩ := c
  refine ⟨{x | ∃ σ ∈ Z, IsPt H ρ (x : R.R →+* Ql l) σ}, fun x hx => ?_,
    girr_points_of_irreducible_lifts Q.a fE g (u.congr fun g hg => (ly.2 g hg).symm) z1 z3 ⟨_, z4⟩, ⟨σy, z4, py⟩, ⟨σ, z5, px⟩⟩
  obtain ⟨σ, hσ, p⟩ := hx
  exact (q.pts x σ p).2 (z2 σ hσ)

theorem comp_irr (fE : FiniteDimensional ℚ_[l] E) (g : LocalLiftingRing.Good l H) (u : IsUniv E H ρb R ρ) {S : Rep n (Ol l) → Prop}
    {I : Ideal R.R} (q : IsQuot H R ρ S I)
    (tr : ∀ σ₁ σ₂ σ₃, Conn H S σ₁ σ₂ → Conn H S σ₂ σ₃ → Conn H S σ₁ σ₃) {y : Pt R} (hy : y ∈ V R I) :
    IsGeometricallyIrreducibleSet R (Comp R I y) := by
  have Q := BreuilKisin.deformationRing_hypotheses_holds
  have pt : ∀ x : Pt R, ∃ σ, IsPt H ρ (x : R.R →+* Ql l) σ := fun x =>
    ((Q.a.ptInt l E R x fE).2.2 n _ ρb ρ u.1).1
  obtain ⟨σy, py⟩ := pt y
  have sy := (q.pts y σy py).1 hy
  have ly := Q.a.pt_lift fE u.1 py
  have hA : ∀ x ∈ Comp R I y, ∀ σ, IsPt H ρ (x : R.R →+* Ql l) σ → Conn H S σy σ := fun x hx σ p => by
    obtain ⟨Z, zI, gz, hy', hx⟩ := hx
    exact conn_of_geometricallyIrreducible Q.a fE g u q zI gz hx hy' p py
  refine ⟨⟨y, comp_of_conn fE g u q ly py py (Conn.refl ly.1 sy)⟩, fun c d hcd => ?_⟩
  by_contra hne
  push Not at hne
  obtain ⟨⟨x₁, h₁, n₁⟩, ⟨x₂, h₂, n₂⟩⟩ := hne
  obtain ⟨σ₁, p₁⟩ := pt x₁
  obtain ⟨σ₂, p₂⟩ := pt x₂
  have c₁ := hA x₁ h₁ σ₁ p₁
  obtain ⟨Z, z1, z2, z3, z4, z5⟩ := tr _ _ _ c₁.symm (hA x₂ h₂ σ₂ p₂)
  have RI := regIff Q.a l n E _ _ R ρ fE g (u.congr fun g hg => ((Q.a.pt_lift fE u.1 p₁).2 g hg).symm)
  obtain ⟨f, hf, ef⟩ := RI.2.2 c
  obtain ⟨f', hf', ef'⟩ := RI.2.2 d
  rcases z3 f f' hf hf' (fun σ hσ => by
    obtain ⟨x, px, -⟩ := RI.1 σ (z1 hσ)
    rw [ef x σ px, ef' x σ px]
    exact hcd x (comp_of_conn fE g (u.congr fun g hg => ((Q.a.pt_lift fE u.1 p₁).2 g hg).symm |>.trans ((Q.a.pt_lift fE u.1 p₁).2 g hg)) q
      ly py px (tr _ _ _ c₁ (Conn.of z1 z2 z3 z4 hσ)))) with w | w
  · exact n₁ (by rw [← ef x₁ σ₁ p₁]; exact w σ₁ z4)
  · exact n₂ (by rw [← ef' x₂ σ₂ p₂]; exact w σ₂ z5)

theorem conn_S {F k₁ : Fld} {P : Ideal Zb} {h₀ : HodgeTateWeightFamily l} (t : At l F P) (le₁ : F ≤ k₁) (f₁ : FiniteDimensional ℚ k₁)
    (rg : Regular n P h₀) {ρ₁ ρ₂ : Rep n (Ol l)} (e : ∀ g ∈ loc F P, red ρ₂ g = red ρ₁ g)
    (c₂ : PadicHodge.D.cris n l k₁ P ρ₂) (d₂ : PadicHodge.D.dR n l F P ρ₂ h₀) (s : simB PadicHodge.D n l F P ρ₁ ρ₂) :
    Conn (loc F P) (PadicHodge.D.S F k₁ P h₀) ρ₁ ρ₂ := by
  have Q := BreuilKisin.deformationRing_hypotheses_holds
  have g := Q.good (l := l) t.1 t.2.1
  have t₁ : At l k₁ P := ⟨f₁, t.2⟩
  obtain ⟨-, -, X, -, h2⟩ := (Q.si n l F P ρ₁ ρ₂).1 s
  obtain ⟨h, k', le, fk, c⟩ := h2 t.2.2
  have c' := Conn.choice Q.a g (fun σ Y r s => Q.L.cj t r (isRep_conjRep₂ r Y) (iso_conjRep₂ Y σ).gen le fk s) c
    (X' := 1) fun g hg => by rw [conjRep_one₂]; exact e g hg
  rw [conjRep_one₂] at c'
  obtain ⟨Z, z1, z2, z3, z4, z5⟩ := c'
  have u := (Q.L.uniq n l F P ρ₂ h₀ h t (z1 z5).1 d₂).1 (z2 ρ₂ z5).1
  have lo : loc k₁ P ≤ loc F P := loc_mono le₁
  have fs := fd_sup fk f₁
  refine Conn.of z1 (fun σ hσ => ⟨(Q.L.uniq n l F P σ h h₀ t (z1 hσ).1 (z2 σ hσ).1).2 fun j hj => (u j hj).symm, ?_⟩) z3 z4 z5
  have c2 : Conn (loc k₁ P) (PadicHodge.D.S k₁ (k' ⊔ k₁) P h) σ ρ₂ := Q.move (Q.good t.1 t.2.1) (Q.good f₁ t.2.1) (Conn.of z1 z2 z3 hσ z5) 1 1
    (fun g hg => by simpa using lo hg)
    (fun τ τ' r s e => Q.S_res (X := 1) t t₁ lo le fs le_sup_left le_sup_right fk r s (by simpa using e)) (by simp) (by simp)
  exact ((connEq Q.a Q.gl Q.lg Q.K) n l k₁ (k' ⊔ k₁) P h σ ρ₂ t₁ le_sup_right fs c2).2
    (fun j hj => by
      have := rg j hj
      rwa [u j hj] at this) c₂

lemma eq_one_on_irreducible_of_pow_eq_one {Z : Set (Pt R)} (G₁ : IsGeometricallyIrreducibleSet R Z) (v : R.R) {N : ℕ} (hN : 0 < N) (h : ∀ y ∈ Z, (y v) ^ N = 1)
    {y₀ : Pt R} (h₀ : y₀ ∈ Z) (h₁ : y₀ v = 1) : ∀ y ∈ Z, y v = 1 := by
  let c : Ql l ⊗[OE E] R.R := 1 ⊗ₜ v
  have bc : ∀ x : Pt R, bar x c = x v := fun x => by simp [c, bar]
  have bd : ∀ (x : Pt R) (a : Ql l), bar x (c - a ⊗ₜ 1) = x v - a := fun x a => by
    rw [map_sub, bc]
    simp [bar]
  have key : ∀ s : Multiset (Ql l), (∀ y ∈ Z, (s.map fun a => y v - a).prod = 0) → ∃ a, ∀ y ∈ Z, y v = a := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro e; simpa using e y₀ h₀
    | cons a s ih =>
      intro e
      let C : Ql l ⊗[OE E] R.R := (s.map fun a => c - a ⊗ₜ 1).prod
      have bC : ∀ x : Pt R, bar x C = (s.map fun a => x v - a).prod := fun x => by
        simp only [C, map_multiset_prod, Multiset.map_map, Function.comp_def, bd]
      rcases G₁.2 (c - a ⊗ₜ 1) C (fun y hy => by
        have := e y hy
        rw [Multiset.map_cons, Multiset.prod_cons] at this
        rw [bd, bC]
        exact this) with w | w
      · exact ⟨a, fun y hy => by
          have := w y hy
          rw [bd] at this
          exact sub_eq_zero.1 this⟩
      · exact ih fun y hy => by rw [← bC]; exact w y hy
  have sp := IsAlgClosed.splits (Polynomial.X ^ N - 1 : Polynomial (Ql l))
  have mo : (Polynomial.X ^ N - 1 : Polynomial (Ql l)).Monic := by
    simpa using Polynomial.monic_X_pow_sub_C (1 : Ql l) hN.ne'
  have fac := sp.eq_prod_roots_of_monic mo
  obtain ⟨a, ha⟩ := key (Polynomial.X ^ N - 1 : Polynomial (Ql l)).roots fun y hy => by
    have := congrArg (Polynomial.eval (y v)) fac
    rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, h y hy, sub_self,
      Polynomial.eval_multiset_prod, Multiset.map_map] at this
    simpa [Function.comp_def] using this.symm
  have : a = 1 := (ha y₀ h₀).symm.trans h₁
  exact fun y hy => (ha y hy).trans this

lemma hom_v {H : Subgroup G} {w : G → ℤ_[l]ˣ} {σ : Rep 2 (Ol l)} (hw : IsHom H w) (hσ : IsHom H σ) :
    IsHom H fun g => eQ w g * (gen σ g).val.det := fun a ha b hb => by
  simp only [eQ, gen, LocalLiftingRing.B.eps_mul, hw a ha b hb, hσ a ha b hb, map_mul, Units.val_mul, Matrix.det_mul, PadicInt.coe_mul]
  ring

lemma tn_c1_entry_eq_mul {A : Type} [CommRing A] (r : Rep 2 A) (θ : G → Aˣ) (g : G) (i j : Fin 2) :
    (show GL (Fin 2) A from tn r (c1 θ) g).val i j = (r g).val i j * θ g := by
  have key : ∀ i : Fin 2, finProdFinEquiv.symm (show Fin (2 * 1) from i) = (i, (0 : Fin 1)) := fun i => by
    rw [Equiv.symm_apply_eq]
    exact Fin.ext (by simp [finProdFinEquiv])
  have := PolarisedDeformation.mk1.tensor_val_apply₂ r (c1 θ) g i j
  rw [key, key] at this
  simpa [TensorProductLifting.dg] using this

theorem twist_sim (hS : PolarisedDeformation.K.Sim) {F : Fld} {P : Ideal Zb} (t : At l F P) {τ τ' : Rep 2 (Ol l)} {ψ : G → (Ol l)ˣ}
    (iτ : IsRep (loc F P) τ) (iτ' : IsRep (loc F P) τ') (sτ : simB PadicHodge.D 2 l F P τ τ) (iψ : IsRep (loc F P) (c1 ψ))
    (h1 : ∀ g ∈ Ine P ⊓ Gal F, ψ g = 1) (hr : ∀ g ∈ loc F P, red τ' g = red τ g)
    (e : ∀ g ∈ loc F P, (gen τ' g).val = ((ψ g : Ol l) : Ql l) • (gen τ g).val) : simB PadicHodge.D 2 l F P τ' τ := by
  have Q := BreuilKisin.deformationRing_hypotheses_holds
  have e' : ∀ g ∈ loc F P, τ' g = (show GL (Fin 2) (Ol l) from tn τ (c1 ψ) g) := fun g hg =>
    Units.ext (Matrix.ext fun i j => Subtype.ext (by
      rw [tn_c1_entry_eq_mul]
      have := congrFun (congrFun (e g hg) i) j
      rw [Matrix.smul_apply, smul_eq_mul] at this
      exact this.trans (mul_comm _ _)))
  have hψ : ∀ g ∈ loc F P, residue (Ol l) (ψ g : Ol l) = 1 := fun g hg => by
    have a := hr g hg
    have b : ∀ i j, residue (Ol l) ((τ g).val i j) * residue (Ol l) (ψ g : Ol l) = residue (Ol l) ((τ g).val i j) := fun i j => by
      have := congrArg (fun M : GL (Fin 2) (kl l) => M.val i j) a
      simp only [red, e' g hg] at this
      change residue (Ol l) ((show GL (Fin 2) (Ol l) from tn τ (c1 ψ) g).val i j) = _ at this
      rw [tn_c1_entry_eq_mul, map_mul] at this
      exact this
    have m : (red τ g).val * (residue (Ol l) (ψ g : Ol l) • (1 : Matrix (Fin 2) (Fin 2) (kl l))) = (red τ g).val := by
      ext i j
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul, mul_comm]
      exact b i j
    have m2 : residue (Ol l) (ψ g : Ol l) • (1 : Matrix (Fin 2) (Fin 2) (kl l)) = 1 := by
      have := congrArg (fun M => ((red τ g)⁻¹).val * M) m
      simpa [← mul_assoc] using this
    simpa using congrFun (congrFun m2 0) 0
  obtain ⟨i1, c1', d1⟩ := (hS l 2 1 F P τ (c1 ψ) t iτ iψ).2.2.2.2.2.1 0 (fun _ => 1) (fun g => by simp)
  have a1 := (Q.L.ine 1 l F P (fun _ => ψ) (fun _ _ => 1) t iψ i1 (fun _ g hg => h1 g hg) c1').1
  have s1 : simB PadicHodge.D 1 l F P (c1 ψ) (c1 fun _ => 1) := Q.dg _ _ t.1 t.2.1 iψ i1 (fun _ g hg => h1 g hg)
    (fun g hg => by
      rw [PolarisedDeformation.mh1.reduction_diagonal, PolarisedDeformation.mh1.reduction_diagonal]
      exact TensorProductLifting.diagonalCharacters_eq_iff.2 fun _ => Units.ext (by simpa using hψ g hg)) fun _ => a1
  have s2 := (hS l 2 1 F P τ (c1 ψ) t iτ iψ).2.2.2.1 τ (c1 fun _ => 1) sτ s1
  refine Q.res (n := 2) t.1 le_rfl ⟨1, fun g hg => ?_⟩ ⟨1, fun g hg => ?_⟩ s2
  · simpa using e' g hg
  · simp only [one_mul, inv_one, mul_one]
    exact Units.ext (Matrix.ext fun i j => by
      rw [tn_c1_entry_eq_mul]
      simp)
end TotallyRealModularity.H.t
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
open PolarisedDeformation (Pt V van IsGeometricallyIrreducibleSet quotientKrullDim Comp eta)
open PolarisedDeformation.th2 (conn_of_geometricallyIrreducible eta_reg)
open PolarisedDeformation.ca1 (mem_van)
open TotallyRealModularity.SerreNebentypus (eQ eO dI)
noncomputable section
namespace TotallyRealModularity.H.t
theorem familyAtL_implication_of_sim (hS : PolarisedDeformation.K.Sim) : FamSOf := by
  intro BL DP CD RT l _ w E F P ρb R ρ σ D hl lar
  have Q := BreuilKisin.deformationRing_hypotheses_holds
  have t : At l F P := ⟨D.fF, D.max, hl⟩
  have fE := D.fE
  have u := D.univ
  have g := Q.good (l := l) D.fF D.max
  have sit : PerfectRingCohomology.UniversalLiftingRingData F P E ρb R ρ := ⟨t, fE, lar, u⟩
  obtain ⟨⟨k', le, fk, cσ⟩, dσ⟩ := D.pnt.ell hl
  have tk : At l k' P := ⟨fk, t.2⟩
  obtain ⟨I, qI, -, -⟩ := BL 2 l F P E ρb R ρ (eta l 2) D.fF D.max hl fE lar u k' le fk
  have hσ := D.pnt.lift
  obtain ⟨y₀, py₀, -⟩ := (regIff Q.a l 2 E (loc F P) ρb R ρ fE g u).1 σ hσ
  have pt : ∀ x : Pt R, ∃ τ, IsPt (loc F P) ρ (x : R.R →+* Ql l) τ := fun x =>
    ((Q.a.ptInt l E R x fE).2.2 2 _ ρb ρ u.1).1
  have hy₀ : y₀ ∈ V R I := (qI.pts y₀ σ py₀).2 ⟨dσ, cσ⟩
  have tr : ∀ σ₁ σ₂ σ₃, Conn (loc F P) (PadicHodge.D.S F k' P (eta l 2)) σ₁ σ₂ → Conn (loc F P) (PadicHodge.D.S F k' P (eta l 2)) σ₂ σ₃ →
      Conn (loc F P) (PadicHodge.D.S F k' P (eta l 2)) σ₁ σ₃ :=
    fun _ _ _ c c' => ((connEq Q.a Q.gl Q.lg Q.K) 2 l F k' P (eta l 2) _ _ t le fk c).1 _ c'
  have G₁ : IsGeometricallyIrreducibleSet R (Comp R I y₀) := comp_irr fE g u qI tr hy₀
  have cl := TotallyRealModularity.H.l.comp_closed fE (TotallyRealModularity.H.l.pt_rat Q.a fE g u hσ py₀ fun g hg i j => D.rat g hg i j) G₁
  have sub : Comp R I y₀ ⊆ V R I := fun z ⟨Z, zI, _, _, hz⟩ => zI hz
  have y₀Z : y₀ ∈ Comp R I y₀ := by
    obtain ⟨_, Z, zI, gz, hy, -⟩ := G₁.1
    exact ⟨Z, zI, gz, hy, hy⟩
  have dm : ((PerfectRingCohomology.dm 2 F P (eta l 2) + 1 : ℕ) : WithBot ℕ∞) ≤ quotientKrullDim R (van R (Comp R I y₀)) := by
    have := RingHom.ker_isPrime y₀
    obtain ⟨𝔮, h𝔮, hle⟩ := Ideal.exists_minimalPrimes_le (show I ≤ RingHom.ker y₀ from hy₀)
    obtain ⟨W, hW, gW, yW, vW⟩ := PolarisedDeformation.ca1.gd fE h𝔮.1.1 (show y₀ ∈ V R 𝔮 from hle)
    have sb : W ⊆ Comp R I y₀ := fun x hx =>
      ⟨W, fun z hz => show I ≤ RingHom.ker z from h𝔮.1.2.trans (hW hz), gW, yW, hx⟩
    exact (DP 2 l F k' P E ρb R ρ (eta l 2) I sit le fk qI 𝔮 h𝔮).trans
      (PolarisedDeformation.ca1.quotientKrullDim_antitone (le_trans (fun r hr => mem_van.2 fun x hx => mem_van.1 hr x (sb hx)) vW))
  have de : PerfectRingCohomology.dm 2 F P (eta l 2) = 4 + PerfectRingCohomology.deg l F P := by
    obtain ⟨J, qJ, -⟩ := PerfectRingCohomology.boxCrystallineQuotientExists_holds 2 l F P E ρb R ρ 1 sit
    obtain ⟨I₀, q₀, -, -⟩ := BL 2 l F P E ρb R ρ (PerfectRingCohomology.eta l 2) D.fF D.max hl fE lar u F le_rfl D.fF
    have := (PerfectRingCohomology.boxEta 2 l F P E ρb R ρ J I₀ sit qJ q₀).1
    exact this.trans (by norm_num)
  have dm' : ((3 + PerfectRingCohomology.deg l F P + 2 : ℕ) : WithBot ℕ∞) ≤ quotientKrullDim R (van R (Comp R I y₀)) := by
    rw [de] at dm
    convert dm using 2
    omega
  have hI : dI w (Ine P ⊓ Gal F) R ρ ≤ van R (Comp R I y₀) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨g, hg, rfl⟩
    have hgl : g ∈ loc F P := ⟨Ideal.inertia_le_stabilizer P hg.1, hg.2⟩
    have ev : ∀ (y : Pt R) τ, IsPt (loc F P) ρ (y : R.R →+* Ql l) τ →
        y (algebraMap _ R.R (eO w E g) * (ρ g).val.det) = eQ w g * (gen τ g).val.det := fun y τ p => by
      have e2 : y (ρ g).val.det = (gen τ g).val.det := by
        have := (y : R.R →+* Ql l).map_det (ρ g).val
        rw [← p g hgl]
        exact this
      rw [map_mul, e2]
      exact congrArg (· * _) (y.commutes _)
    obtain ⟨k, hk⟩ := PolarisedDeformation.mk1.exists_pow_Gal fk g
    have l1 : 1 ≤ l - 1 := by
      have := (Fact.out : l.Prime).two_le
      omega
    obtain ⟨m, hm⟩ : ∃ m, (k + 1) * (l - 1) = m + 1 :=
      ⟨(k + 1) * (l - 1) - 1, (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos k) l1)).symm⟩
    have hp : g ^ (m + 1) ∈ Ine P ⊓ Gal k' := ⟨pow_mem hg.1 _, by rw [← hm, pow_mul]; exact pow_mem hk _⟩
    have w1 : w (g ^ (m + 1)) = 1 := by
      rw [PolarisedDeformation.mk1.pow_hom D.tch.fz.1 hgl m, ← hm, mul_comm, pow_mul, D.tch.ord g hgl, one_pow]
    have pw : ∀ y ∈ Comp R I y₀, (y (algebraMap _ R.R (eO w E g) * (ρ g).val.det)) ^ (m + 1) = 1 := fun y hy => by
      obtain ⟨τ, pτ⟩ := pt y
      have sτ := (qI.pts y τ pτ).1 (sub hy)
      have lτ := Q.a.pt_lift fE u.1 pτ
      have rk := lτ.1.mono (loc_mono le)
      have e := PolarisedDeformation.mk1.pow_hom (hom_v D.tch.fz.1 lτ.1.1) hgl m
      rw [ev y τ pτ, ← e]
      have := CD l k' P τ fk D.max hl rk sτ.2 ((Q.L.res 2 l F k' P τ τ t tk (loc_mono le) lτ.1 rk (.refl _ _)).2 _ sτ.1) _ hp
      simpa [eQ, w1] using this
    have cst := eq_one_on_irreducible_of_pow_eq_one G₁ _ (Nat.succ_pos m) pw y₀Z (by rw [ev y₀ σ py₀]; exact D.pnt.det g hg)
    exact mem_van.2 fun y hy => by rw [map_sub, cst y hy, map_one, sub_self]
  obtain ⟨Z₀, G₀, d₀, i₀, hZ₀⟩ := RT l w E F P ρb R ρ (Comp R I y₀) (3 + PerfectRingCohomology.deg l F P) D.two D.tch D.fF D.max fE u D.det G₁ dm' hI
  have hZ : Z₀ ⊆ Comp R I y₀ := fun y' hy' => by
    obtain ⟨y, hy, ψ, iψ, h1, eψ⟩ := hZ₀ y' hy'
    obtain ⟨τ, pτ⟩ := pt y
    obtain ⟨τ', pτ'⟩ := pt y'
    have lτ := Q.a.pt_lift fE u.1 pτ
    have lτ' := Q.a.pt_lift fE u.1 pτ'
    have sτ := (qI.pts y τ pτ).1 (sub hy)
    have s := twist_sim hS t lτ.1 lτ'.1 (Q.of_conn t le fk (Conn.refl lτ.1 sτ)) iψ h1
      (fun g hg => (lτ'.2 g hg).trans (lτ.2 g hg).symm) fun g hg => by
        have a := congrArg Units.val (pτ' g hg)
        have b := congrArg Units.val (pτ g hg)
        rw [← a, ← b]
        exact eψ g hg
    have c := conn_S t le fk (eta_reg P fun _ _ => rfl) (fun g hg => (lτ.2 g hg).trans (lτ'.2 g hg).symm) sτ.2 sτ.1 s
    obtain ⟨Z, zI, gz, h0, hyZ⟩ := hy
    exact comp_of_conn fE g u qI hσ py₀ pτ' (tr _ _ _ (conn_of_geometricallyIrreducible Q.a fE g u qI zI gz hyZ h0 pτ py₀) c.symm)
  refine ⟨Z₀, G₀, d₀, i₀, fun y hy τ pτ => ?_⟩
  obtain ⟨Z, zI, gz, h0, hyZ⟩ := cl fun r hr => hy (mem_van.2 fun x hx => mem_van.1 hr x (hZ hx))
  exact Q.of_conn t le fk (conn_of_geometricallyIrreducible Q.a fE g u qI zI gz h0 hyZ py₀ pτ)
end TotallyRealModularity.H.t
end
end
section
namespace TotallyRealModularity.H
theorem closureConditionsTensorRestrict_holds (hS : PolarisedDeformation.K.Sim) : ClosureConditionsTensorRestrict := t.closureConditionsTensorRestrict_of_sim hS
theorem famSOf (hS : PolarisedDeformation.K.Sim) : FamSOf := t.familyAtL_implication_of_sim hS
end TotallyRealModularity.H
end
