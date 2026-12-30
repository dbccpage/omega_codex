import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.InducedAxis.LocalMapFactorisation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.InducedAxis.HeckePolynomials
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.OccurrenceByKernel

noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Fam.Tr
open Filter Topology NumberField Main.LayerFamilies
open ArtinGalois.Fam (SatAt UnrAt Datum Arith WeightDiamondIwasawaAlgebra SrW AbstractLevelHeckeAlgebra EvF IsForm)
open PadicHodge (Qp)
variable {J : ArtinGalois.Fam.Base} {D : Datum J} {c : ArtinGalois.Fam.Coef J} {𝔊 : ArtinGalois.Fam.Loci D c} {φ : RamanujanSelberg.G D.K D.N → ℂ} {𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ} {χ : Arith D}

theorem map_iwasawa_mem {p : ℕ} [Fact p.Prime] {O R G H : Type} [CommRing O] [PComplete p O] [CommRing R] [CommGroup G] [TopologicalSpace G] [CommGroup H]
    [TopologicalSpace H] [IsFiniteZpModule p H] (b : G ≃ₜ* H) (f : Iwasawa O G →+* R) (S : Subring R) (o : ∀ a, f (algebraMap O _ a) ∈ S)
    {u : G → R} (e : ∀ g, f (Iwasawa.of O g) = u g) (m : ∀ g, u g ∈ S) (lc : ∀ᶠ g in 𝓝 1, u g = 1) (a) : f a ∈ S := by
  obtain rfl := funext e
  let χ : H →* Sˣ := (((f.toMonoidHom.comp (Iwasawa.of O)).codRestrict S m).comp b.symm.toMonoidHom).toHomUnits
  have lc := (b.symm.continuous.tendsto' 1 1 (map_one b.symm)).eventually lc
  have := Iwasawa.ringHom_ext (p := p) ⊥ (F := f.comp (Iwasawa.push O (b.symm : H →ₜ* G)).toRingHom)
    (F' := S.subtype.comp (Iwasawa.eval ((f.comp (algebraMap O _)).codRestrict S o) ⊥ χ
      (.of_isOpen_ker ⊥ (Subgroup.isOpen_of_mem_nhds _ (lc.mono fun _ h => MonoidHom.mem_ker.2 (Units.ext (Subtype.ext h)))))))
    (.of_isOpen_ker ⊥ (Subgroup.isOpen_of_mem_nhds _ (lc.mono fun _ h => MonoidHom.mem_ker.2 (Units.ext ((congrArg f (Iwasawa.push_of ..)).trans h)))))
    (by simp) fun g => by simp; rfl
  have inv : Iwasawa.push O (b.symm : H →ₜ* G) (Iwasawa.push O (b : G →ₜ* H) a) = a := by
    rw [Iwasawa.push_push, show (b.symm : H →ₜ* G).comp (b : G →ₜ* H) = .id _ from DFunLike.ext _ _ b.symm_apply_apply, Iwasawa.push_id]
  exact Set.mem_of_eq_of_mem ((congrArg f inv).symm.trans (RingHom.congr_fun this _)) (Subtype.prop _)

theorem coef_mem {p : ℕ} [Fact p.Prime] (a : Qp p) : ∀ᶠ C : Coef p in atTop, a ∈ C.1 :=
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) a)
  (eventually_ge_atTop (Coef.mk (.adjoin ℚ_[p] {a}))).mono fun _ le => le (IntermediateField.mem_adjoin_simple_self _ a)

theorem exists_coef {p : ℕ} [Fact p.Prime] {O W T U G H : Type} [CommRing O] [PComplete p O] [CommRing W] [PComplete p W] [CommRing T] [CommRing U]
    [CommGroup G] [TopologicalSpace G] [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] [Algebra (Iwasawa O G) T] (b : G ≃ₜ* H)
    (fin : Module.Finite (Iwasawa O G) T) (t : T →+* U) (s : Iwasawa W G →+* U) (i : O →+* W) (comm : ∀ a, t (algebraMap _ _ a) = s (Iwasawa.mapCoeff G i a))
    (x : T →+* Qp p) (y : U →+* Ultra ℂ_[p]) (ext : ∀ a, y (t a) = ArtinGalois.Fam.cstQ p (x a)) (le : ∀ a, ‖x a‖ ≤ 1) (C₀ : Coef p)
    (hO : ∀ o : O, x (algebraMap (Iwasawa O G) _ (algebraMap _ _ o)) ∈ C₀.1) (hW : ∀ w : W, y (s (algebraMap _ _ w)) ∈ C₀.WW)
    (u : G → Qp p) (e : ∀ g, x (algebraMap _ _ (Iwasawa.of O g)) = u g) (cu : Continuous u) {N : ℕ} (N0 : 0 < N) (pw : ∀ g, u g ^ N = 1)
    (gen : ∀ A : Subring U, (∀ x, t x ∈ A) → (∀ x, s x ∈ A) → ∀ u, u ∈ A) : ∃ C : Coef p, (∀ a, x a ∈ C.1) ∧ ∀ a, y a ∈ C.WW := by
  have rt := fun g => (Polynomial.mem_nthRootsFinset N0 _).2 (pw g)
  have : DiscreteTopology (Polynomial.nthRootsFinset N (1 : Qp p)) := Finite.instDiscreteTopology
  have lc : ∀ᶠ g in 𝓝 1, u g = 1 := by
    simpa [← e 1] using ((IsLocallyConstant.iff_continuous _).2 (cu.subtype_mk (p := (· ∈ Polynomial.nthRootsFinset N 1)) rt)).eventually_eq 1
  obtain ⟨F, top⟩ := fin.1
  obtain ⟨C, sub, hu, hF⟩ := ((eventually_ge_atTop C₀).and (((Polynomial.nthRootsFinset N 1).eventually_all.2 fun a _ => coef_mem a).and
    (F.eventually_all.2 fun a _ => coef_mem (x a)))).exists
  have m (a) : x a ∈ C.1 := by
    obtain ⟨f, -, rfl⟩ := Submodule.mem_span_finset.1 (top.ge (Submodule.mem_top (x := a)))
    simp only [map_sum, Algebra.smul_def, map_mul]
    exact sum_mem fun a h => mul_mem (map_iwasawa_mem (p := p) b (x.comp (algebraMap _ _)) C.1.toSubring (fun o => sub (hO o)) e (fun g => hu _ (rt g)) lc _) (hF a h)
  have w (a) : y (t a) ∈ C.WW := by rw [ext]; exact (oW C ⟨x a, (mem_O C).2 ⟨m a, le a⟩⟩).2
  exact ⟨C, m, gen (C.WW.comap y) w (map_iwasawa_mem (p := p) b (y.comp s) _ (fun a => Coef.ultralimitRing_mono sub (hW a)) (by simp [comm])
    (fun g => w (algebraMap _ _ (Iwasawa.of O g))) (lc.mono fun g h => by rw [ext, e, h, map_one]))⟩

theorem lim_conj {p : ℕ} [Fact p.Prime] {T : ℕ → Type} [∀ n, CommRing (T n)] (f : ∀ n, T n →+* Qp p) (y : (∀ n, T n) → Qp p) (C : Coef p)
    (m : ∀ t, y t ∈ C.1) (le : ∀ t, ‖y t‖ ≤ 1) (l : ∀ t : ∀ n, T n, Tendsto (fun n => f n (t n)) NatHyperfilter (𝓝 (y t)))
    (u : ∀ σ : ℕ → Qp p →+* Qp p, (∀ n a, ‖σ n a‖ = ‖a‖) → (∀ n, ∀ a ∈ C.1, σ n a = a) →
      (∀ t : ∀ n, T n, Tendsto (fun n => σ n (f n (t n))) NatHyperfilter (𝓝 (y t))) → ∀ᶠ n in NatHyperfilter, f n = (σ n).comp (f n)) : ∀ᶠ n in NatHyperfilter, ∀ t, f n t ∈ C.O := by
  by_contra no
  obtain ⟨t, no⟩ := Filter.skolem.1 ((Ultrafilter.eventually_not.2 no).mono fun _ => not_forall.1)
  have nm (σ : Qp p ≃ₐ[ℚ_[p]] Qp p) (a) : ‖σ a‖ = ‖a‖ := (spectralNorm_eq_of_equiv σ a).symm
  have fix : ∀ᶠ n in NatHyperfilter, ∀ σ : C.1.fixingSubgroup, σ.1 (f n (t n)) = f n (t n) := by
    by_contra no
    obtain ⟨σ, no⟩ := Filter.skolem.1 ((Ultrafilter.eventually_not.2 no).mono fun _ => not_forall.1)
    have e : ∀ n, ∀ a ∈ C.1, (σ n).1 a = a := fun n a h => (σ n).2 ⟨a, h⟩
    obtain ⟨n, a, b⟩ := (no.and (u (fun n => (σ n).1.toAlgHom.toRingHom) (fun _ => nm _) e fun t => tendsto_iff_norm_sub_tendsto_zero.2 <|
      (tendsto_iff_norm_sub_tendsto_zero.1 (l t)).congr fun n => by rw [← nm (σ n), map_sub, e n _ (m t)]; rfl)).exists
    exact a (RingHom.congr_fun b _).symm
  obtain ⟨n, a, b, c⟩ := (no.and (fix.and ((l t).eventually_mem
    ((IsUltrametricDist.isOpen_closedBall 0 one_ne_zero).mem_nhds (mem_closedBall_zero_iff.2 (le t)))))).exists
  exact a ((mem_O C).2 ⟨(InfiniteGalois.fixedField_fixingSubgroup C.1).le b, mem_closedBall_zero_iff.1 c⟩)

variable (hF : Main.FamilyTheorems) (hM : AuxiliaryFamilyStatements) {x : 𝓕.TT →+* Qp J.p} (cl : 𝓕.Cl χ x)
include hF hM cl

theorem moduleFinite_and_norm_le_one : Module.Finite (WeightDiamondIwasawaAlgebra D c) 𝓕.TT ∧ ∀ a, ‖x a‖ ≤ 1 := by
  obtain ⟨H, C, rfl, h, -⟩ := hF.up.spec J D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨-, -, -, -, -, fin, -, -, -, -, n, -⟩ := (hM.fake J D c H C 𝓕.can h).2 φ 𝓕
  exact ⟨fin, fun a => (n χ x a cl).1⟩

theorem pt_coef {y} (ext : 𝓕.Ext x y) : ∃ C : Coef J.p, (∀ a, x a ∈ C.1) ∧ ∀ a, y a ∈ C.WW := by
  obtain ⟨_, _⟩ := CompletedScalarExtension.pComplete hM c
  obtain ⟨⟨n, ⟨b⟩⟩, -⟩ := hM.weights J D c
  obtain ⟨fin, le⟩ := moduleFinite_and_norm_le_one hF hM cl
  obtain ⟨e, he⟩ := exists_ultralimitRing_equiv c
  have ww : ∀ w : c.WW, w.1 ∈ (coef c).WW := e.surjective.forall.2 fun w => by rw [he]; exact w.2
  obtain ⟨N, N0, pw⟩ := (cl.2.1.prod_mk χ.fδ).exists_pow_eq_one
  exact exists_coef (O := c.O) (W := c.WW) (CompletedScalarExtension.prodBasis b D.r) fin 𝓕.toW 𝓕.sW (ArtinGalois.Fam.oW c)
    (Algebra.TensorProduct.tmul_one_eq_one_tmul (R := WeightDiamondIwasawaAlgebra D c) (A := 𝓕.TT) (B := SrW D c)) x y ext.1 le (coef c)
    (fun o => (congrArg (· ∈ c.Ep) (cl.2.2.1 o)).mpr ((mem_O (coef c)).1 o.2).1) (fun w => (congrArg (· ∈ (coef c).WW) (ext.2 w)).mpr (ww w))
    (fun g => (χ.μ g.1).1 * χ.δ g.2) cl.2.2.2.1 (χ.cμ.fst'.mul χ.cδ.snd') N0
    (fun g => (mul_pow ..).trans ((congrArg (fun z => (z.1 g.1).1 * (z.2 g.2).1) pw).trans (mul_one (1 : Qp J.p))))
    (CompletedScalarExtension.tensor_gen (O := WeightDiamondIwasawaAlgebra D c) (T := 𝓕.TT) (W := SrW D c))

theorem appr_coef {C : Coef J.p} (m : ∀ a, x a ∈ C.1) {Fs : ℕ → _} {f : ∀ n, AbstractLevelHeckeAlgebra D c n →+* Qp J.p} (sp : ∀ᶠ n in NatHyperfilter, ArtinGalois.Aut.Sph (Fs n))
    (hf : ∀ᶠ n in NatHyperfilter, IsForm n χ (Fs n) ∧ EvF n χ (Fs n) (f n)) (l : ArtinGalois.Fam.IsLim (x.comp 𝓕.πT) f) : ∀ᶠ n in NatHyperfilter, ∀ t, f n t ∈ C.O := by
  refine lim_conj f (x.comp 𝓕.πT) C (fun _ => m _) (fun _ => (moduleFinite_and_norm_le_one hF hM cl).2 _) l fun σ nm fix l' => ?_
  obtain ⟨H, K, rfl, h, -⟩ := hF.up.spec J D c 𝔊 𝓕.ok.1 𝓕.can
  have good : K.Good (x.comp 𝓕.πT) := cl.1
  have a := (hf.and sp).mono fun n k => And.intro k.1.2.1 (h.form n χ _ _ _ cl.2.1 k.1.1 k.2 k.1.2 rfl).2.1
  have mo (o : c.O) : o.1 ∈ C.1 := (congrArg (· ∈ C.1) (cl.2.2.1 o)).mp (m _)
  have mg (g d) : (χ.μ g).1 * χ.δ d ∈ C.1 := (congrArg (· ∈ C.1) (cl.2.2.2.1 (g, d))).mp (m _)
  refine (hF.up.f73 J D c H K h χ (x.comp 𝓕.πT) cl.2.1 ⟨_, cl.2.2, fun s z k => congrArg (x.comp (algebraMap 𝓕.A _)) (𝓕.compat s z k)⟩ good.2.1.1.2.1).1
    good.2.1.1 f (fun n => (σ n).comp (f n)) a (a.mono fun n ⟨⟨⟨o, g, k⟩, d⟩, occ⟩ => ?_) l l'
  refine ⟨⟨⟨fun z => (congrArg (σ n) (o z)).trans (fix n _ (mo z)), fun z => (congrArg (σ n) (g z)).trans (fix n _ (by simpa using mg z 1)),
    fun z => (k z).imp fun _ k a e => (nm n _).trans_le (k a e)⟩, fun z => (congrArg (σ n) (d z)).trans (fix n _ (by simpa using mg 1 _))⟩, ?_⟩
  rwa [RingHom.comp_assoc, ArtinGaloisProofs.F8F_rec.occurs_comp_iff]

end ArtinSoluble.L.Fam.Tr
