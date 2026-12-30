import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CuspidalCohomology.ListCohomology
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CuspidalCohomology.Main
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CuspidalCohomology.ListSmooth
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.SphericalAction
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
noncomputable section
namespace ArtinSoluble.X.CuspidalCohomology
open NumberField Filter Matrix ArtinSoluble.L.Op
open ArtinGalois.Z (FiniteAdelicGeneralLinear₂ finitePlaceInclusion₂ cpt)
open Z.K (cob)
variable {K : IntermediateField ℚ Qb} [NumberField K] {N : ℕ} {δ H : Type} [Fintype δ] [DecidableEq δ] [AddCommGroup H] [Module ℂ H]

namespace ProductLevel
open Cl AdelicRules MonoidAlgebra
variable {w : RamanujanSelberg.Pl K} {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {V : GL (Fin N) K →* Matrix δ δ ℂ}

theorem gen_mem {G : Type} [Group G] {U : Subgroup G} {u} (h : u ∈ U) : MonoidAlgebra.of ℂ G u - 1 ∈ (ArithmeticGroupCohomology.Level.triv ℂ U).ideal := Ideal.subset_span ⟨⟨u, h⟩, rfl⟩

theorem mem_hecke {G : Type} [Group G] {U : Subgroup G} {r : MonoidAlgebra ℂ G} (h : ∀ (M : Type) [AddCommGroup M] [Module ℂ M] (π : Representation ℂ G M) y,
    (∀ u ∈ U, π u y = y) → ∀ u ∈ U, π u (π.asAlgebraHom r y) = π.asAlgebraHom r y) : r ∈ (ArithmeticGroupCohomology.Level.triv ℂ U).hecke := by
  let I := (ArithmeticGroupCohomology.Level.triv ℂ U).ideal
  obtain ⟨π, e⟩ : ∃ π : Representation ℂ G (_ ⧸ I), π.asAlgebraHom = Algebra.lsmul ℂ ℂ _ := (MonoidAlgebra.lift ℂ _ G).surjective _
  have := h _ π (Submodule.Quotient.mk 1)
  simp only [← π.asAlgebraHom_of, e, Algebra.lsmul_coe, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.eq] at this
  refine (Submodule.span_le (p := Submodule.comap (LinearMap.toSpanSingleton (MonoidAlgebra ℂ G) _ r) I)).2 ?_
  rintro _ ⟨u, rfl⟩
  have := this (fun _ => gen_mem) u u.2
  rwa [← sub_one_mul] at this

theorem comm_mem {G : Type} [Group G] {U : Subgroup G} {r d : MonoidAlgebra ℂ G} (hd : d ∈ (ArithmeticGroupCohomology.Level.triv ℂ U).hecke) {u} (m : u ∈ U) (c : Commute r d) :
    r * MonoidAlgebra.of ℂ G u * d - d * (r * MonoidAlgebra.of ℂ G u) ∈ (ArithmeticGroupCohomology.Level.triv ℂ U).ideal := by
  convert Ideal.mul_mem_left _ r (sub_mem (hd _ (gen_mem m)) (Ideal.mul_mem_left _ d (gen_mem m))) using 1
  rw [← mul_assoc, ← c.eq]; noncomm_ring

theorem exists_cl {A T M : Type} [AddCommGroup A] [Module ℂ A] [CommRing T] [Algebra ℂ T] [AddCommGroup M] [Module T M] (c : A →ₛₗ[algebraMap ℂ T] M)
    (I : Submodule ℂ H) {F : H → M} (inj : Set.InjOn F I) (lin : ∀ (c : ℂ) y z, y ∈ I → z ∈ I → F (c • y + z) = algebraMap ℂ T c • F y + F z) :
    F 0 = 0 ∧ ∃ cl : A →ₗ[ℂ] H, ∀ η, ∀ y ∈ I, F y = c η → cl η = y := by
  let _ := Module.compHom M (algebraMap ℂ T)
  have z : F 0 = 0 := by simpa using lin 1 0 0
  let f : I →ₗ[ℂ] M := ⟨⟨(F ·), fun x y => by simpa using lin 1 x y⟩, fun t x => show _ = algebraMap ℂ T t • F x by simpa [z] using lin t x 0⟩
  obtain ⟨g, e⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj.injective)
  exact ⟨z, I.subtype ∘ₗ g ∘ₗ ⟨c.toAddHom, c.map_smulₛₗ⟩, fun η y m h => congrArg Subtype.val ((congrArg g h.symm).trans (LinearMap.congr_fun e ⟨y, m⟩))⟩

variable (w) in
theorem val_unif : Valued.v (SymplecticTransfer.unif w).val = WithZero.exp (-1 : ℤ) := by
  have h0 : (SymplecticTransfer.unif w).val ≠ 0 := (SymplecticTransfer.unif w).ne_zero
  have e : Valued.v (SymplecticTransfer.unif w).val = WithZero.exp (WithZero.log (Valued.v (SymplecticTransfer.unif w).val)) :=
    (WithZero.exp_log ((Valuation.ne_zero_iff _).2 h0)).symm
  have n1 := SymplecticTransfer.norm_of_val w e
  have n2 := SymplecticTransfer.norm_unif_zpow w (1 : ℤ)
  rw [zpow_one] at n2
  rw [n2] at n1
  have h1 : WithZero.log (Valued.v (SymplecticTransfer.unif w).val) = -1 :=
    (_root_.zpow_right_injective₀ (SymplecticTransfer.residueCard_pos₃ w) (SymplecticTransfer.one_lt_residueCard₇ w).ne' n1).symm
  rw [e, h1]

theorem locGL_eq_localEmbedding (g : GL (Fin N) (w.adicCompletion K)) : ArithmeticGroupCohomology.localToAdelicGL w g = finitePlaceInclusion₂ w g := cpt_ext fun v => by
  obtain rfl | n := eq_or_ne v w
  · rw [component_localEmbedding₃]; exact Units.ext (Matrix.ext fun _ _ => AutomorphicRepresentationsGL.ev_update_self ..)
  · rw [cpt_jF_of_ne n, ← map_one (cpt (N := N) v)]; exact Units.ext (Matrix.ext fun _ _ => AutomorphicRepresentationsGL.ev_update_ne n ..)

variable (N w) in
def hk (j : ℕ) : MonoidAlgebra ℂ (FiniteAdelicGeneralLinear₂ K N) := ArithmeticGroupCohomology.dbl ℂ (ArithmeticGroupCohomology.localToAdelicGL w) (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) (UnitaryTraceFormula.tk w N j)

theorem hk_eq {ϖ} (u : RamanujanSelberg.Unif w ϖ) (j) : hk N w j = ∑ h ∈ (finite_orbit (N := N) (RamanujanSelberg.blockScalarDiagonal j ϖ)).toFinset, MonoidAlgebra.of ℂ _ (finitePlaceInclusion₂ w h.out) := by
  have u' : RamanujanSelberg.Unif w (SymplecticTransfer.unif w) := ProductLevel.val_unif w
  have e : UnitaryTraceFormula.tk w N j = RamanujanSelberg.blockScalarDiagonal j (SymplecticTransfer.unif w) := Units.ext (congrArg Matrix.diagonal (funext fun i => by by_cases h : i.1 < j <;> simp [h]))
  generalize SymplecticTransfer.unif w = π at u' e
  unfold RamanujanSelberg.Unif at u u'
  have : ((RamanujanSelberg.blockScalarDiagonal j π : GL (Fin N) _) : _ ⧸ RamanujanSelberg.KO w N) = (RamanujanSelberg.blockScalarDiagonal j ϖ : GL (Fin N) _) := QuotientGroup.eq.2
    ⟨RamanujanSelberg.blockScalarDiagonal j ⟨⟨π.1⁻¹ * ϖ, show Valued.v (π.1⁻¹ * ϖ.1) ≤ 1 by rw [Valuation.map_mul, Valuation.map_inv, show Valued.v ϖ.1 = Valued.v π.1 from u.trans u'.symm, inv_mul_cancel₀ ((Valuation.ne_zero_iff _).2 π.ne_zero)]⟩, ⟨ϖ.1⁻¹ * π, show Valued.v (ϖ.1⁻¹ * π.1) ≤ 1 by rw [Valuation.map_mul, Valuation.map_inv, show Valued.v π.1 = Valued.v ϖ.1 from u'.trans u.symm, inv_mul_cancel₀ ((Valuation.ne_zero_iff _).2 ϖ.ne_zero)]⟩, Subtype.ext (by simp [mul_assoc]), Subtype.ext (by simp [mul_assoc])⟩,
      Units.ext ((Matrix.diagonal_map rfl).trans (.trans (congrArg _ (funext fun i => by by_cases h : i.1 < j <;> simp [h])) (Matrix.diagonal_mul_diagonal ..).symm))⟩
  rw [hk, ← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL, e, ArithmeticGroupCohomology.dbl, this, finsum_mem_eq_finite_toFinset_sum _ (finite_orbit _)]
  exact Finset.sum_congr rfl fun _ _ => congrArg (MonoidAlgebra.of ℂ _) (locGL_eq_localEmbedding _)

theorem commute_heckeElement {g : FiniteAdelicGeneralLinear₂ K N} (h : cpt w g = 1) (j) : Commute (MonoidAlgebra.of ℂ _ g) (hk N w j) := by
  rw [hk_eq (ProductLevel.val_unif w)]; exact .sum_right _ _ _ fun _ _ => (commute_localEmbedding₃ h _).map _

theorem right_heckeElement_eq_spherical {ϖ} (u : RamanujanSelberg.Unif w ϖ) (j) (η : AdelicCochain K N ℂ δ) : right.asAlgebraHom (hk N w j) η = sph w (RamanujanSelberg.blockScalarDiagonal j ϖ) η := by
  funext t a
  simp only [hk_eq u, sph, finsum_mem_eq_finite_toFinset_sum _ (finite_orbit _), map_sum, Representation.asAlgebraHom_of, LinearMap.sum_apply, Finset.sum_apply]; rfl

theorem sph_zero {η : AdelicCochain K N ℂ δ} (h : IsComplexCochain V U η) (m : ∀ g ∈ RamanujanSelberg.KO w N, finitePlaceInclusion₂ w g ∈ U) (ϖ) : sph w (RamanujanSelberg.blockScalarDiagonal 0 ϖ) η = η := by
  have o : MulAction.orbit (RamanujanSelberg.KO w N) (QuotientGroup.mk (s := RamanujanSelberg.KO w N) 1) = {QuotientGroup.mk 1} :=
    Set.range_eq_singleton fun k => QuotientGroup.eq.2 (show (k.1 * 1)⁻¹ * 1 ∈ RamanujanSelberg.KO w N by simp)
  funext t a
  rw [show RamanujanSelberg.blockScalarDiagonal (n := N) 0 ϖ = 1 from Units.ext Matrix.diagonal_one, sph, o, finsum_mem_singleton]
  obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO w N) 1
  rw [e, one_mul, h.right _ (m _ k.2)]

open ArtinGaloisProofs.l1c in
theorem exists_act [IsTotallyComplex K] (o : IsOpen (U : Set (FiniteAdelicGeneralLinear₂ K N))) {J : ∀ w : RamanujanSelberg.Pl K, Subgroup (GL (Fin N) (w.adicCompletion K))}
    (hU : ∀ u, u ∈ U ↔ ∀ w, cpt w u ∈ J w) (le : ∀ w, J w ≤ RamanujanSelberg.KO w N) {r} (hr : r ∈ (ArithmeticGroupCohomology.Level.triv ℂ U).hecke) :
    ∃ (S : _) (T : Type) (_ : CommRing T) (_ : Algebra ℂ T) (a : (ArithmeticGroupCohomology.Level.triv ℂ U).Act T), ArtinGalois.RCt.IsLevelOutsideGL (E := K) (ArithmeticGroupCohomology.Level.triv ℂ U) S ∧ (∃ t, a.op t = r) ∧
      ∀ w ∉ S, ∀ j, ∃ t, a.op t = hk N w j := by
  let Λ := ArithmeticGroupCohomology.Level.triv ℂ U
  have mJ (w g) : finitePlaceInclusion₂ w g ∈ U ↔ g ∈ J w := (hU _).trans ⟨fun h => by simpa using h w, fun h v => by
    obtain rfl | n := eq_or_ne v w
    exacts [by rwa [component_localEmbedding₃], by rw [cpt_jF_of_ne n]; exact one_mem _]⟩
  have ko := eventually_jF_mem (o.mem_nhds U.one_mem)
  have eJ : ∀ᶠ w in cofinite, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin N) := ko.mono fun w h => ((le w).antisymm fun g m => (mJ ..).1 (h g m)).trans RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL
  have lev : ArithmeticGroupCohomology.IsLev J := ⟨fun w => ⟨(Set.ext (mJ w) : finitePlaceInclusion₂ w ⁻¹' (U : Set (FiniteAdelicGeneralLinear₂ K N)) = J w) ▸ o.preimage (continuous_localEmbedding₅ w), (le w).trans RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL.le⟩, eJ⟩
  have hK : Λ.K = ArithmeticGroupCohomology.prodGL J := Subgroup.ext fun u => (hU u).trans (by rw [ArithmeticGroupCohomology.prodGL, Subgroup.mem_iInf]; rfl)
  have pl (v) (e : J v = SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (i j) : hk N v i ∈ Λ.hecke ∧ hk N v i * hk N v j - hk N v j * hk N v i ∈ Λ.ideal :=
    place (E := K) (N := N) Λ v (fun x hx => by rw [hK] at hx ⊢; exact fac (E := K) v x hx) (res_triv (E := K) Λ hK e e fun _ _ => rfl) _ _ (heckeElement_apply_ne_eq_zero (E := K) v i) (heckeElement_apply_ne_eq_zero (E := K) v j)
  have cm (r : MonoidAlgebra ℂ (FiniteAdelicGeneralLinear₂ K N)) : ∀ᶠ w in cofinite, ∀ j, r * hk N w j - hk N w j * r ∈ Λ.ideal := by
    induction r using MonoidAlgebra.induction_on <;> [rename_i g; rename_i x y a b; rename_i c x a]
    · filter_upwards [ko, eJ, ClassesAllLevels.eventually_cpt g] with w a b c j
      have := comm_mem (pl w b j j).1 (a _ c) (commute_heckeElement (g := g * (finitePlaceInclusion₂ w (cpt w g))⁻¹) (by simp) j)
      rwa [← map_mul, inv_mul_cancel_right] at this
    · filter_upwards [a, b] with w a b j
      rw [add_mul, mul_add, add_sub_add_comm]; exact Λ.ideal.add_mem (a j) (b j)
    · filter_upwards [a] with w a j
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]; exact Λ.ideal.smul_of_tower_mem c (a j)
  obtain ⟨S, hS⟩ := (eventually_cofinite.1 (eJ.and (cm r))).exists_finset
  replace hS (w) (h : w ∉ S) := not_not.1 (mt (hS w).2 h)
  obtain ⟨a, -, ha⟩ := (ArithmeticGroupCohomology.actMk ℂ (FiniteAdelicGeneralLinear₂ K N) (Option ({w // w ∉ S} × ℕ)) Λ).1 (·.elim r fun x => hk N x.1.1 x.2)
    (Option.rec hr fun x => (pl _ (hS _ x.1.2).1 _ 0).1) (by
      rintro (_ | ⟨⟨v, hv⟩, i⟩) (_ | ⟨⟨w, hw⟩, j⟩) <;> dsimp only [Option.elim]
      · rw [sub_self]; exact Λ.ideal.zero_mem
      · exact (hS w hw).2 j
      · exact sub_mem_comm_iff.1 ((hS v hv).2 i)
      obtain rfl | n := eq_or_ne w v
      · exact (pl w (hS w hw).1 i j).2
      have : Commute (hk N v i) (hk N w j) := by rw [hk_eq (ProductLevel.val_unif v)]; exact .sum_left _ _ _ fun _ _ => commute_heckeElement (cpt_jF_of_ne n _) j
      rw [this.eq, sub_self]; exact Λ.ideal.zero_mem)
  exact ⟨S, _, _, _, a, ⟨⟨J, lev, hK, (hS · · |>.1)⟩, J, lev, (hS · · |>.1), fun _ _ => rfl⟩, ⟨_, ha none⟩, fun w h j => ⟨_, ha (some (⟨w, h⟩, j))⟩⟩

theorem bottomDegree_eq_low [IsTotallyComplex K] : AutomorphicCohomology.cohomologyBottomDegree K N = low K N := by
  rw [low, IsTotallyComplex.finrank, Nat.mul_div_cancel_left _ two_pos, Nat.choose_two_right, mul_comm]
  simp only [AutomorphicCohomology.cohomologyBottomDegree, InfinitePlace.nrComplexPlaces, ← Nat.card_eq_fintype_card]

theorem isCocycle_sub_smul {n η θ} (a : IsCoc V U n η) (b : IsCoc V U n θ) (e : ℂ) : IsCoc V U n (η - e • θ) :=
  ⟨(cx V U).sub_mem a.1 ((cx V U).smul_mem e b.1), fun s h => by simp [a.2.1 s h, b.2.1 s h], (LinearMap.ker (cochainCoboundaryEnd : Module.End ℂ (AdelicCochain K N ℂ δ))).sub_mem a.2.2 ((LinearMap.ker (cochainCoboundaryEnd : Module.End ℂ (AdelicCochain K N ℂ δ))).smul_mem e b.2.2)⟩
end ProductLevel

theorem exists_small [IsTotallyComplex K] (pos : 0 < N) {wt} {V : GL (Fin N) K →* Matrix δ δ ℂ} (hV : ArtinGalois.RCt.IsWt (E := K) wt (rows V))
    {P : AutomorphicRepresentationsGL.Cusp K (Fin N)} (hP : P.Wt wt) {E : RamanujanSelberg.Pl K → Polynomial ℂ} (hE : ∀ᶠ w in cofinite, ∀ j ≤ N, L.Op.eigen w (E w) j = UnitaryTraceFormula.ev w N j (RamanujanSelberg.satR P w)) :
    ∃ H, IsFin (E := K) P H ∧ Small V E H.π := by
  obtain ⟨H, fin, key⟩ := exists_fin (E := K) pos hV hP
  refine ⟨H, fin, fun W o => ?_⟩
  obtain ⟨U, le, neat, J, hU, hJ, -⟩ := Cl.exists_neat_product_subgroup o (ClassesAllLevels.nonempty_place₅ K).some
  refine ⟨U, le, neat, fun r hr => ?_⟩
  obtain ⟨S, T, _, _, a, lev, ⟨t, rfl⟩, hs⟩ := ProductLevel.exists_act neat.isOpen hU hJ (ProductLevel.mem_hecke hr)
  choose! s hs using hs
  rw [ProductLevel.bottomDegree_eq_low] at key
  obtain ⟨F, bij, lin, op⟩ : ∃ F : H.Y → AutomorphicCohomology.coefficientCohomology a (rows V) (ArtinGalois.Z.iK K N) (low K N), IsCl (E := K) P H s a F :=
    (key _ S lev T a s fun v h j _ => show a.op _ - ProductLevel.hk N v j ∈ _ by rw [hs v h, sub_self]; exact Submodule.zero_mem _).2
  obtain ⟨c, sur, hc⟩ := exists_coh V U a (low K N)
  let I := Representation.invariants (H.π.comp U.subtype)
  have iso (y) : LocallySymmetricDeRham.IsIsotypicVector (ArithmeticGroupCohomology.Level.triv ℂ U) H y ↔ y ∈ I := forall_congr' fun u => Eq.congr_right (one_smul ℂ y)
  have mI {y} : y ∈ I ↔ ∀ u ∈ U, H.π u y = y := Subtype.forall
  simp only [iso] at bij lin op
  obtain ⟨F0, cl, hcl⟩ := ProductLevel.exists_cl c I bij.2.1 lin
  have it {w} (hw : w ∉ S) {ϖ} (u : RamanujanSelberg.Unif w ϖ) (j) (e : ℂ) (n : ℕ) : ∀ {η}, IsCoc V U (low K N) η →
      (Exact (IsComplexCochain V U) ((fun θ => sph w (RamanujanSelberg.blockScalarDiagonal j ϖ) θ - e • θ)^[n] η) ↔ (s w j - algebraMap ℂ T e) ^ n • c η = 0) := by
    induction n with
    | zero => intro η h; rw [pow_zero, one_smul]; exact (hc η h).1.symm
    | succ n ih =>
      intro η h
      have k := (hc η h).2 (s w j)
      rw [hs w hw, ProductLevel.right_heckeElement_eq_spherical u] at k
      rw [Function.iterate_succ_apply, ih (ProductLevel.isCocycle_sub_smul k.1 h e), map_sub, k.2, c.map_smulₛₗ, pow_succ, mul_smul, sub_smul]
  have val {η} (h : IsClass (IsComplexCochain V U) E η) : cl η ∈ I ∧ F (cl η) = c η := by
    obtain ⟨y, m, e⟩ := bij.2.2 (show IsEig (E := K) P s (c η) by
      filter_upwards [h.eig, hE, S.eventually_cofinite_notMem] with w k e hw j m
      rw [← e j (Finset.mem_Icc.1 m).2]
      exact (k _ (ProductLevel.val_unif w) j (Finset.mem_Icc.1 m).2).imp fun n => (it hw (ProductLevel.val_unif w) j _ n ⟨h.1, h.2, h.3⟩).1)
    rw [hcl η y m e]; exact ⟨m, e⟩
  refine ⟨cl, Set.Subset.antisymm (Set.image_subset_iff.2 fun η h => mI.1 (val h).1) fun y m => ?_, fun η h => ?_⟩
  · obtain ⟨η, h, eq⟩ := sur (F y)
    refine ⟨η, ⟨h.1, h.2.1, h.2.2, ?_⟩, hcl η y (mI.2 m) eq.symm⟩
    filter_upwards [bij.1 (mI.2 m), hE, S.eventually_cofinite_notMem, Cl.eventually_jF_mem (neat.isOpen.mem_nhds U.one_mem)] with w k e hw ko ϖ u j l
    rw [e j l]
    obtain rfl | pos := j.eq_zero_or_pos
    · use 1
      rw [Function.iterate_one, ProductLevel.sph_zero h.1 ko, show UnitaryTraceFormula.ev w N 0 (RamanujanSelberg.satR P w) = 1 by simp [UnitaryTraceFormula.ev, Multiset.esymm], one_smul, sub_self]
      exact ((Cl.cx V U).map Cl.cochainCoboundaryEnd).zero_mem
    exact (k j (Finset.mem_Icc.2 ⟨pos, l⟩)).imp fun n z => (it hw u j _ n h).2 (by rwa [eq])
  obtain ⟨m, e⟩ := val h
  obtain ⟨z, k⟩ := hc η ⟨h.1, h.2, h.3⟩
  exact ⟨by rw [← z, ← e, ← F0, bij.2.1.eq_iff m I.zero_mem], hcl _ _ (mI.2 (hr _ H.π _ (mI.1 m))) ((op t _ m).trans (by rw [e, (k t).2]))⟩

end ArtinSoluble.X.CuspidalCohomology
