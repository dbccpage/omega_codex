import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.Domination
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.FunctionalEquation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.FullTorusArc
noncomputable section
namespace ArtinSoluble.L.SliceTheory
open Function Charts
open G (Spec Full SkewPair polys rk deg Distinct)
open G.Can (BundledLayer Case Ker)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {O O' ι κ σ : Type} [CommRing O] [CommRing O']
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] {M : Meas X} {Q : Finset D.Probe}

theorem exists_full (T : SliceModulus D) (Q : Finset D.Probe) : ∃ (G : Type) (_ : CommGroup G) (_ : TopologicalSpace G) (_ : IsFiniteZpModule p G)
    (_ : IsMulTorsionFree G) (E : Edge p G) (γ : _) (h : (Fam.edge D.B D.K T.S).IsHom E γ), Surjective γ ∧
    (∀ g, E.ℓ (γ g) = (Fam.edge D.B D.K T.S).ℓ g) ∧ E.D = (Fam.edge D.B D.K T.S).D.map γ.toMonoidHom ∧
    (∀ q ∈ Q, γ (cl D.K T.S q.φ) = 1) ∧ Pt.IsFull (X := X) ⟨T, Edge.map h (.id X.Λ)⟩ Q := by
  obtain ⟨Z⟩ := Diag.nonempty_tor Q T.lv
  refine ⟨Z.G, _, _, Z.fin, Z.free, Z.E, Z.γ, Z.hom, Z.surj, Z.ell, Z.units, Z.kills, fun _ => Z.thru, fun G _ _ _ _ E γ h k a z => ?_⟩
  obtain ⟨j, -, e⟩ := Z.factor (X := X) h k
  exact (e a).symm.trans ((congrArg j z).trans j.map_zero)

theorem Diag.finish (hM : M.Laws) (s : (⊤ : D.Layer).Splits Q) {Ω : Type} [Field Ω] (V : Val p Ω) {x : Pt X V.O} (n : x.Near) (r : M.Reg x) (thru : x.Thru Q)
    {y : KuriharaNumbers.BoundaryTwist D.B D.K X.Λ O} (good : Good M Q y) (l : y.T ≤ x.T.lv) (u : ∀ a, IsUnit ((y.raise l).f a) ↔ IsUnit (x.f a)) (q) :
    letI d t := V.red (∑ b, M.BaseFieldPolynomials b x Q t {q}); d true ≠ 0 ∧ d true ≠ d false := by
  have e : (fun q => (lnK Q q).mark D.K) = marks Q := funext fun q => (PlaceAboveAuxiliaryPrime.mark_of_split inf_le_right).trans (one_smul (𝔾 p) _)
  have «to» : x.to .K 1 = x.tw := (KuriharaNumbers.BoundaryTwist.mul_one _).trans (congrArg (KuriharaNumbers.BoundaryTwist.mk x.T.lv) (RingHom.ext fun a => congrArg x.f (KuriharaNumbers.BoundaryExpansions.lower_self le_rfl a)))
  have A (b) : At b .K x 1 (lnK Q) := ⟨fun _ => rfl, fun _ _ => inf_le_right, KuriharaNumbers.KuriharaLevel.isFin_one, fun q => thru q q.2,
    fun i j m => Subtype.ext (s.distinct _ i.2 _ j.2 (by simpa [lnK, PlaceAboveAuxiliaryPrime.w] using m))⟩
  have thr (t b) := hM.through n (A b) t fun _ => rfl
  have eq (t b) := hM.A_eq n (A b) t fun _ => rfl
  rw [«to», e] at thr eq
  have out := (thr true true).base.notMem
  have reg (t b) : IsUnit ((M.sys t b .K).val (y.raise l)) := (u _).2 (r t b)
  have : Good M Q (y.raise l) := ⟨fun t b => (good.thr t b).raise l out, reg, by simpa only [KuriharaNumbers.Ratio.raise (good.thr _ _) l out (reg _ _)] using good.diag⟩
  have := (this.generise (fun a => (u a).1) fun t b => (thr t b).base.root).diag q
  simpa only [Meas.BaseFieldPolynomials, eq, V.isUnit_iff, map_sub, sub_ne_zero] using this

theorem Meas.Laws.eventually_diag (hM : M.Laws) (am : M.Ample) (s : (⊤ : D.Layer).Splits Q) : ∃ T : SliceModulus D,
    ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] [Uncountable Ω] (x : Pt X Ω), T ≤ x.T → x.IsFull Q →
    ∃ (V : Val p Ω) (x₀ : Pt X V.O), x₀.map V.inc = x ∧ Injective x₀.tw.coef ∧ (∀ a, V.red (x₀.tw.coef a) = 0 ↔ a ∈ X.𝔓) ∧ M.Reg x₀ ∧
      ∀ q, letI d t := V.red (∑ b, M.BaseFieldPolynomials b x₀ Q t {q}); d true ≠ 0 ∧ d true ≠ d false := by
  obtain ⟨S, T₀, reg⟩ := eventually_big.1 (hM.eventually_reg am)
  obtain ⟨T₁, ST, -⟩ := exists_sliceModulus_unramOutside S ⟨D.K, .inl rfl⟩
  obtain ⟨T, U, Z, TU, UT, good⟩ := Diag.exists_good hM am s (T₀ ⊔ T₁)
  refine ⟨T, fun Ω _ _ _ _ x le full => ?_⟩
  have l : U ≤ x.T.lv := UT.trans le
  have SU : S.S ⊆ U.S := fun _ m => TU (.inr (ST m))
  obtain ⟨pr, ax⟩ := isPrime_axis (X := X) Z.E
  obtain ⟨j, j1, j2⟩ := Z.anti X SU
  have cov := Ideal.map_map (I := X.𝔓) (algebraMap X.Λ _) j
  rw [j1] at cov
  generalize X.𝔓.map (algebraMap X.Λ (Z.E.𝔸 X.Λ)) = P at pr ax good cov
  have hom : (Fam.edge D.B D.K x.T.S).IsHom Z.E (Z.γ.comp (Cl.map le_rfl (KuriharaNumbers.BoundaryExpansions.sub l))) :=
    have h := Fam.isHom_map D.B (le_refl D.K) (KuriharaNumbers.BoundaryExpansions.sub l)
    ⟨fun d m => Z.hom.mem _ (h.mem d m), fun d m => (Z.hom.ker _ (h.mem d m)).trans (h.ker d m)⟩
  have ker (a) (z : x.f a = 0) : ((Z.tw X).raise l).f a = 0 :=
    (Lead.map_map _ Z.hom hom (fun _ => rfl) a).trans (full.ker _ _ _ hom (by simpa using Z.kills) a z)
  have co (a : X.Λ) : ((Z.tw X).raise l).f (algebraMap _ _ a) = algebraMap _ _ a := by
    rw [← Z.coef, IsScalarTower.algebraMap_apply X.Λ (Iwasawa X.Λ (Cl D.K.toSubgroup x.T.lv.S))]
    exact (RingHom.congr_fun (KuriharaNumbers.BoundaryExpansions.iw_raise_eq_comp_lower (x := Z.tw X) l) _).trans (by simp [KuriharaNumbers.BoundaryTwist.coef])
  have cm (a : X.Λ) : algebraMap _ _ a ∈ P.comap ((Z.tw X).raise l).f ↔ a ∈ X.𝔓 := by rw [Ideal.mem_comap, co, ← ax]; rfl
  obtain ⟨V, g, eg, cen⟩ := exists_val (X := X) x.f (P.comap ((Z.tw X).raise l).f) (fun a z => by rw [Ideal.mem_comap, ker a z]; exact P.zero_mem) (Ideal.ext cm)
  have g0 {a} (z : g a = 0) : x.f a = 0 := by rw [← eg, RingHom.comp_apply, z, map_zero]
  have cg (a) : (Pt.tw ⟨x.T, g⟩).coef a = g (algebraMap _ _ a) := congrArg g (IsScalarTower.algebraMap_apply ..).symm
  have inj : Injective (Pt.tw ⟨x.T, g⟩).coef := (injective_iff_map_eq_zero _).2 fun a z => by
    have := ker _ (g0 (cg a ▸ z))
    rw [co, IsScalarTower.algebraMap_apply X.Λ (Iwasawa X.Λ Z.G), map_eq_zero_iff _ (Edge.algebraMap_injective ..)] at this
    simpa using congrArg (Iwasawa.aug X.Λ Z.G) this
  have axis (a) : V.red ((Pt.tw ⟨x.T, g⟩).coef a) = 0 ↔ a ∈ X.𝔓 := by rw [cg, cen, cm]
  have near : Pt.Near ⟨x.T, g⟩ := Gen.near ⟨Ω, V, ⟨x.T, g⟩, inj, axis⟩
  have r : M.Reg ⟨x.T, g⟩ := reg ⟨Ω, V, ⟨x.T, g⟩, inj, axis⟩ ⟨SU.trans (KuriharaNumbers.BoundaryExpansions.sub l), fun a z => full.covers _ a (g0 z), fun a z => by
    rw [← Diag.proj_lower SU l, ← j2, ← cov]; exact Ideal.mem_map_of_mem j ((cen a).1 z)⟩ fun _ m => l (TU (.inl m))
  refine ⟨V, ⟨x.T, g⟩, congrArg (Pt.mk x.T) eg, inj, axis, r, ?_⟩
  refine Diag.finish hM s V near r (fun q m => Subtype.ext ((RingHom.congr_fun eg _).trans (full.thru q m)))
    (good _ (algebraMap _ P.ResidueField) (by simp)) l fun a => ?_
  rw [V.isUnit_iff, isUnit_iff_ne_zero]
  exact ((Ideal.algebraMap_residueField_eq_zero (I := P)).trans (cen a).symm).not

end ArtinSoluble.L.SliceTheory
