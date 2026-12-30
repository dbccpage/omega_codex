import Gln.GaussianModel.ArthurParameters.SquareIntegrable.Lamination.Nef.ColouredModule
import Gln.GaussianModel.ArthurParameters.Tower.Lift.ProductFunctor
import Gln.GaussianModel.ArthurParameters.Tower.Lift.Naturality
import Gln.GaussianModel.ArthurParameters.Tower.Defs
import Gln.GaussianModel.Ramanujan.Averaging.GridLifts

namespace ArthurParameters.Tower

open CategoryTheory Limits RamanujanBound Variety Filter GrMod Pairing RamanujanBound.Lift Spectator Function
open scoped PowerSeries LaurentSeries

noncomputable section

set_option linter.unusedSectionVars false

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {P : Variety k} [P.Projective] [P.Integral] {Γ Ω : Type} [Group Γ]
  [MeasurableSpace Ω] [MulAction Γ Ω] {𝒞 : Colours Ω} [𝒞.Invariant Γ] {π : P.Covering Γ} {O : π.Operators 𝒞} {B : P.Params} {q : ℕ} {𝔏 : (base k q).Alg} [Nonneg 𝔏]
  {C : ℕ → LenCat k} (L : ∀ n, O.Start p (C n) (C (n + 1))) {z : P.Point} (hz : z ∈ π.Z)

theorem sum_overlap_le {ι : Type} [Fintype ι] {c : ι → 𝒞} (d : Pairwise (Disjoint on c)) (I : Γ →₀ ℝ) (A : 𝒞) :
    ∑ i, |overlap A I (c i)| ≤ (I.sum fun _ r => |r|) * 𝒞.mass A := by
  have key (A : 𝒞) (s : Finset ι) : ∑ i ∈ s, 𝒞.mass (c i ⊓ A) ≤ 𝒞.mass (s.sup c ⊓ A) := by
    induction s using Finset.cons_induction with
    | empty => exact 𝒞.mass_nonneg _
    | cons i s n ih =>
      grw [Finset.sum_cons, Finset.sup_cons, ih, inf_sup_right, 𝒞.mass_sup ((Finset.disjoint_sup_right.2 fun j m => d (by grind)).mono inf_le_left inf_le_left)]
  simp only [overlap, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, Finset.sum_mul]
  refine (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_comm.trans_le (Finset.sum_le_sum fun γ _ => ?_))
  simp only [smul_eq_mul, abs_mul, abs_of_nonneg (𝒞.mass_nonneg _), ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ((key ..).trans ((𝒞.mass_mono inf_le_right).trans (by simp))) (abs_nonneg _)

theorem hasValues {c : Coords P} {b ν Z φ} (h : HasFunctor c (eqns O.toAlg B) b ν) (val : ∀ {C : LenCat k} (M : GrMod O.deg C), (under M).el.Regular c.S.deg 0 →
    Nil (eqns O.toAlg B) M → LiesOn B.ideal M → ν C M = ∑ n : Fin (c.r + 1), Z n * len (M.obj (n.1 • c.S.deg)) + (φ : _ →ₗ[ℝ] ℝ) (c.cls O B.ideal hz M)) :
    HasValues c hz h.sections Z φ := fun {D N g w} good killed cls => by
  have reg : (under (N.twist g)).el.Regular c.S.deg 0 := fun n => good_twist_elements (E := under N) (by rw [zero_add]; exact good n)
  have lies : LiesOn B.ideal (N.twist g) := liesOn_span (fun v => ⟨_, B.eqn_mem v⟩) fun v _ _ => killed v _ _
  have nil : Nil (eqns O.toAlg B) (N.twist g) := Set.forall_mem_range.2 fun v => Filter.eventually_atTop.2 ⟨1, fun | d + 1, _ => lies _ (by
    rw [pow_succ', Function.comp_apply, ← Algebra.smul_def]; exact Submodule.smul_mem_smul (Ideal.subset_span ⟨v, rfl⟩) trivial)⟩
  refine ⟨reg, nil, fun F => (val _ (regular_map F.toFunctor c.polarises reg) (nil.map _) fun x m a b => ?_).trans ?_⟩
  · exact (F.congr_map (lies x m a b)).trans (F.map_zero ..)
  · simp only [cls, map_smul, smul_eq_mul, mul_add, Finset.mul_sum, len_obj F.toFunctor, mul_left_comm]

section

variable {L} {c : Segre q P} {b : ℕ} {ν : ∀ C : LenCat k, GrMod (box O.toAlg 𝔏).deg C → ℝ} {h : HasFunctor c.coords (inl O.toAlg 𝔏 '' eqns O.toAlg B) b ν}
  {D : LenCat k⸨X⸩} {𝓣 : h.sections.Lifted C D} {a : B.τ → k⟦X⟧} {M : GrMod O.deg (Fam C)} {r : (glue fun n => (L n).module) ⟶ M}
  (E : ∀ N, Assembled L a c.S.deg (h.lifted N 𝓣) r) {N N' N'' : Spectator.Sheaf 𝔏} {u : N ⟶ N'} {v : N' ⟶ N''}

theorem elementMap_comp {E F G : P.Sheaf D} (f : E ⟶ F) (g : F ⟶ G) (m) : (f ≫ g).el m = g.el (f.el m) := congr($(modMap_comp (FreydMitchellEmbedding D) f g) m)

abbrev sheafLiftFunctor : Spectator.Sheaf 𝔏 ⥤ P.Sheaf D where
  obj N := (E N).E
  map u := Assembled.hom (h.liftedMap 𝓣 u) (E _) (E _)
  map_id N := (E N).ext _ fun g m => by rw [Assembled.hom_of, h.liftedMap_id]; simp
  map_comp _ _ := (E _).ext _ fun g m => by rw [elementMap_comp, Assembled.hom_of, Assembled.hom_of, Assembled.hom_of, h.liftedMap_comp]; rfl

instance : (sheafLiftFunctor E).Additive := ⟨(E _).ext _ fun g m => by
  rw [Hom.el, Hom.el, modMap_add, LinearMap.add_apply, Assembled.hom_of, Assembled.hom_of, Assembled.hom_of, h.liftedMap_add]; exact map_add ((E _).of g) _ _⟩

theorem sheafLiftFunctor_map_smul (N) (x : k) (g) : ((sheafLiftFunctor E).map (x • 𝟙 N)).app g = (E N).E.act g g (algebraMap k _ x) := by
  refine GrMod.congr_app (g := scal (𝒜 := selfAlg P) (E N).E x) ((E N).ext _ fun g m => (Assembled.hom_of ..).trans ?_) g
  have e y : Hom.el (X := P) (scal (𝒜 := selfAlg P) (E N).E x) y = algebraMap k P.A x • y :=
    mod_induction (fun g m => (modMap_of ..).trans ((E N).E.smul_of _ (SetLike.algebraMap_mem_graded P.deg x) (zero_add g) m).symm)
      (fun _ _ a b => by rw [map_add, a, b, smul_add]) y
  have : scal ((twists M).obj g) x = (twists M).act g g (algebraMap k P.A x) := GrMod.hom_ext fun _ => congrArg (M.act _ _) (IsScalarTower.algebraMap_apply k P.A O.B x)
  rw [e, h.liftedMap_smul, this]
  exact (congrArg (E N).sat.hom.hom ((twists M).smul_of _ (SetLike.algebraMap_mem_graded P.deg x) (zero_add g) m).symm).trans (map_smul ..)

variable (lat : ∀ᶠ g in far c.S.deg, ∀ N, (h.small N).sections.lattice (M.twist g))
include lat

theorem sheafLiftFunctor_map_injective (i : Sheaf.InjOn (.Iic b) u) : Function.Injective ((sheafLiftFunctor E).map u).el.hom := by
  refine (exact_of_far c.polarises.ample ((sheafLiftFunctor E).map u).el ((sheafLiftFunctor E).map u).el.hom.range (E _).sat.saturated (E _).sat.saturated (fun x => ⟨x, rfl⟩) ?_).1
  filter_upwards [lat, (E N).eventually, (E N').eventually] with g l a b
  refine ⟨fun x d z => ?_, fun _ _ => id⟩
  obtain ⟨m, rfl⟩ := a.2 x d
  rw [(map_eq_zero_iff _ ((ModuleCat.mono_iff_injective _).1 (h.mono 𝓣 i l))).1 (b.1 _ ((Assembled.hom_of ..).symm.trans z)), map_zero]

theorem sheafLiftFunctor_map_exact (s : Sheaf.LeftExact (.Iic b) u v) (g) : Lift.Exact (((sheafLiftFunctor E).map u).app g) (((sheafLiftFunctor E).map v).app g) := by
  have zero : (sheafLiftFunctor E).map u ≫ (sheafLiftFunctor E).map v = 0 := by rw [← Functor.map_comp, s.zero, Functor.map_zero]
  have mem x : ((sheafLiftFunctor E).map v).el (((sheafLiftFunctor E).map u).el x) = 0 := by rw [← elementMap_comp, zero]; simp
  refine ⟨GrMod.congr_app zero g, (GrMod.exact_iff (.mk _ _ zero)).1 ((exact_iff_mod (FreydMitchellEmbedding D) _).2 fun y => ⟨?_, fun ⟨x, e⟩ => e ▸ mem x⟩) g⟩
  refine (exact_of_far c.polarises.ample ((sheafLiftFunctor E).map u).el ((sheafLiftFunctor E).map v).el.hom.ker (E _).sat.saturated (E _).sat.saturated mem ?_).2 y
  filter_upwards [lat, (E N').eventually, (E N'').eventually] with g l a b
  refine ⟨fun _ _ => (map_eq_zero_iff _ (sheafLiftFunctor_map_injective E lat s.inj)).1, fun y d z => ?_⟩
  obtain ⟨m, rfl⟩ := a.2 y d
  obtain ⟨x, rfl⟩ := (ShortComplex.moduleCat_exact_iff _).1 (h.exact 𝓣 s l).2 m (b.1 _ ((Assembled.hom_of ..).symm.trans z))
  exact ⟨_, Assembled.hom_of ..⟩

theorem sheafLiftFunctor_map_surjOn (s : Sheaf.Short (.Iic b) u v) : P.SurjOn .univ ((sheafLiftFunctor E).map v).el.hom := surjOn_of_far c.polarises.ample <| by
  filter_upwards [lat, (E N'').eventually] with g l a y d
  obtain ⟨m, rfl⟩ := a.2 y d
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective _).1 (h.epi 𝓣 s l) m
  exact ⟨_, Assembled.hom_of ..⟩

end

variable [PerfectField k] [Countable k] [sm : π.Smooth] {F : Fld p} (Λ : π.Laminates 𝒞 F) (lef : P.WeakLefschetz₃ π.I) (hB : B.Regular)
  (lci : ∀ y, z ≤ y → ∃ l, y.Equations z.ideal (B.forms ++ l))
include Λ lef hB lci

theorem exists_valued (dom : (Average.family B).Horizontal P.generic) (c : Coords P) (b : ℕ) : ∃ (r : ℕ) (std : Fin (c.r + 1) → P.Mod → ℝ), ∃ G ∈ far c.S.deg,
    ∀ {ν} (h : HasFunctor c (eqns O.toAlg B) b ν) {D} (𝓣 : h.sections.Lifted C D) {Z φ}, HasValues c hz h.sections Z φ →
    (∀ I : Γ →₀ ℝ, ∃ b, ∀ A, |φ (overlap A I)| ≤ b * 𝒞.mass A) → ∀ {a}, IsArc a → ∀ {M} {q : (glue fun n => (L n).module) ⟶ M}, (∀ b, IsQuot (arcIdeal B a) q b) →
    (∀ g ∈ G, h.sections.lattice (M.twist g)) ∧ ∃ E : Assembled L a c.S.deg 𝓣 q, IsLift B a c.S.deg r (fun g => len (E.E.obj g)) E.E ∧
      ∀ x ∈ π.Z, ∀ V : P.Mod, V.Over x → ∀ A, E.K.cls x V A = (∑ n, Z n * std n V) * 𝒞.mass A + φ (meet p π z x V A) := by
  have hh := c.polarises
  have le : B.ideal ≤ z.ideal := B.ideal_le.2 fun v => (lci z le_rfl).elim fun _ e => e.mem (B.form v) (by simp [Params.forms])
  have perfect := perfect_cutSheaf lci
  have weight := Λ.isWeight_rootEuler lef
  have H := source L hB hh
  have add := Λ.additive_rootEuler lef
  obtain ⟨std, hs, limit⟩ : ∃ std : Fin (c.r + 1) → P.Mod → ℝ, (∀ n, Variety.IsAdditive π.Z (std n)) ∧ ∀ n {a}, IsArc a → ∀ x ∈ π.Z, ∀ g,
      (((P.O.quot (flatLimit B a x.ideal)).twist g).twist (n.1 • c.S.deg)).rootEuler p 0 = std n (x.sheaf.twist g) :=
    ⟨_, fun n => additive_tor (S := π.Z) (additive_direct (add.twist (n.1 • c.S.deg)) (P.cutMap B.ideal)) _ fun V o => (P.cutMap B.ideal).finOn_tor o (sm.projDimLE V),
      fun n _ arc _ m => flatLimit_direct hB arc m (add.twist (n.1 • c.S.deg))⟩
  have ray : OnRay c.S.deg (.range fun n : ℕ => n • c.S.deg) := ⟨0, fun _ => .imp fun _ e => e ▸ (zero_add _).symm⟩
  obtain ⟨w, good, lens⟩ := on_fibre L H
  obtain ⟨r, G, hG, lifts⟩ := Tower.exists_assembled L H sm.out dom ray ((Set.finite_Iic b).image (· • c.S.deg)) (ray.far (good.and lens))
  refine ⟨r, std, G, hG, fun h D 𝓣 Z φ values small a arc M q hq => ?_⟩
  refine (lifts _ D 𝓣 rfl rfl (fun g good => ⟨_, fun n W N q pres =>
    HasValues.fibre values le perfect add (L n) pres (fun j => (good _ ⟨j, rfl⟩).1 n W N q pres) fun j => (good _ ⟨j, rfl⟩).2 n W N q pres⟩) a arc M q hq
    (fun T J _ A g => (∑ n, Z n * (((P.O.quot J).twist g).twist (n.1 • c.S.deg)).rootEuler p 0) * 𝒞.mass A +
    φ (overlap A (crossOn (·.rootEuler p 0) le T (((P.cutMap B.ideal).pull (P.O.quot J)).twist g)))) fun T J _ base sub => ⟨?_, fun g =>
      ⟨_, fun A => (add_le_add le_rfl (le_of_abs_le ((small _).choose_spec A))).trans (add_mul ..).ge⟩⟩).imp_right (.imp fun E ⟨lift, e⟩ => ?_)
  · exact (ray.far (eventually_good_tensor (O := O) (p := p) hh.ample (T.cyclic J base))).mono fun g good n W A N r i ir ri =>
      HasValues.colour values le perfect weight (L n) base sub ir ri fun j => good _ ⟨j, rfl⟩ (L n) W
  have hl : Variety.IsAdditive π.Z fun V => ∑ n, Z n * std n V := ⟨fun n => by simp [(hs _).null n], fun f g o i e s => by
    simp only [(hs _).exact f g o i e s, mul_add, Finset.sum_add_distrib]⟩
  refine ⟨lift, fun x m V o => congrFun ((E.K.isClass (lift.flatOn arc dom hh sm.out)).ext ((IsWeight.of_additive hl upper fun _ _ _ _ => rfl).isClass_mass.add (weight.isClass hz φ))
    hh.ample (fun x m g => (eventually_far.1 (e (π.closure x m 1) x.ideal Covering.base_closure.ge) g).mono fun n e => funext fun A => ?_) x m V o)⟩
  refine (E.K.cls_twist m x.over ..).trans ((e A).trans ?_)
  rw [weight.crossOn_flatLimit hz hB arc le perfect]
  simp only [limit _ arc x m]; rfl

variable (𝔏) in
include hz in
set_option maxHeartbeats 600000 in
theorem exists_lifts [B.Good π.I] (R : Average.Roots B) (acyclic : Acyclic 𝔏 (1 : ℤ)) (cost : ℕ) : ∃ (β : _) (b : _) (d : _) (std : Spectator.Sheaf 𝔏 → P.Mod → ℝ), ∀ n,
    ∃ t : Fin R.s → Fin n → k⸨X⸩, (∀ i, (t i).Injective) ∧ ∀ {ι : Type} [Fintype ι] {c : ι → 𝒞} {w : ι → Bundle 𝔏 →₀ ℝ}, Pairwise (Disjoint on c) → (∀ i, IsBoundedBundleCombination cost (w i)) →
    ∀ e > 0, ∃ D : LenCat k⸨X⸩, D.Over F ∧ ∀ a : Fin R.s → Fin n, ∃ L : Lifts π 𝒞 R 𝔏 β b d e D, (∀ i, L.a i = t i (a i)) ∧ ∀ N, ∀ x ∈ π.Z, ∀ V : P.Mod, V.Over x → ∀ A,
      (L.col N).cls x V A = e⁻¹ * std N V * 𝒞.mass A + e⁻¹ * ∑ i, Finsupp.linearCombination ℝ (euler N cost) (w i) * meet p π z x V A (c i) := by
  obtain ⟨O, reg, start⟩ := Λ.exists_start lef sm.out
  obtain ⟨C, first, ⟨L⟩⟩ : ∃ C : ℕ → LenCat k, C 0 = F.spaces k ∧ Nonempty (∀ n, O.Start p (C n) (C (n + 1))) := by
    choose next lies L using start
    let C : ℕ → {D : LenCat k // D.Over F} := Nat.rec ⟨_, F.spaces_over k⟩ fun _ D => ⟨_, lies D D.2⟩
    exact ⟨fun n => (C n).1, rfl, ⟨fun n => (L _ (C n).2).some⟩⟩
  obtain ⟨c, -⟩ := exists_segre (Classical.arbitrary (Coords P)) q
  have hh := c.polarises
  obtain ⟨b₀, Z, big⟩ := exists_big c O hz p acyclic (reg _ hB) (perfect_cutSheaf lci) cost
  obtain ⟨r, std, G, hG, valued⟩ := exists_valued L hz Λ lef hB lci (B.horizontal_generic π.I) c.toCoords b₀
  obtain ⟨K, hK, cheap⟩ := exists_euler_le 𝔏 cost
  obtain ⟨b, bound, le, le'⟩ := (cheap.and ((eventually_ge_atTop b₀).and (eventually_ge_atTop c.r))).exists
  have pol : B.generic.Polarises c.S.deg := (hh.extend _).cut _
  obtain ⟨m, ne, gen⟩ := ((eventually_ne_atTop 0).and (pol.ample.eventually_generated 0)).exists
  rw [zero_add] at gen
  let β : B.generic.CMBound := ⟨m • c.S.deg, r • c.S.deg, -(r • c.S.deg), pol.nsmul ne, gen⟩
  obtain ⟨u, ind, zero⟩ := Average.exists_arcs k
  let ι : k⟦X⟧ →ₐ[k] k⸨X⸩ := ⟨algebraMap _ _, fun x => (Average.algebraMap_laurent x).symm⟩
  have inj : Function.Injective ι := IsFractionRing.injective k⟦X⟧ k⸨X⸩
  refine ⟨β, b, fun x V => ∑ n, |Z n| * |std n V| + K * (cross π (·.rootEuler p 0) z x V).sum fun _ r => |r|,
    fun N V => ∑ n, Z n * Module.finrank k (N.mod.deg (n.1 : ℤ)) * std n V, fun n => ⟨fun i x => ι (u (Nat.pair i x)),
    fun i x y e => Fin.ext (Nat.pair_eq_pair.1 (ind.injective (inj e))).2, fun {κ _ A w} dis cheap e pos => ?_⟩⟩
  obtain ⟨ν, h, val⟩ := big dis cheap e⁻¹ (by positivity)
  obtain ⟨D, hD, ⟨𝓣⟩⟩ := h.sections.exists_lifted C first
  obtain ⟨φ, hφ⟩ : ∃ φ : Spectator.Sheaf 𝔏 → (𝒞 → ℝ) →ₗ[ℝ] ℝ, ∀ N f, φ N f = e⁻¹ * ∑ i, Finsupp.linearCombination ℝ (euler N cost) (w i) * f (A i) :=
    ⟨fun N => e⁻¹ • ∑ i, Finsupp.linearCombination ℝ (euler N cost) (w i) • LinearMap.proj (A i), by simp⟩
  have size (N : Spectator.Sheaf 𝔏) : 0 ≤ N.size b := (Nat.cast_nonneg _).trans (le_size N le_rfl)
  have small N (I : Γ →₀ ℝ) A : |φ N (overlap A I)| ≤ N.size b / e * (K * I.sum fun _ r => |r|) * 𝒞.mass A := by
    refine le_of_le_of_eq (b := e⁻¹ * (K * N.size b * ((I.sum fun _ r => |r|) * 𝒞.mass A))) ?_ (by ring)
    grw [hφ, abs_mul, abs_of_pos (inv_pos.2 pos), Finset.abs_sum_le_sum_abs, ← sum_overlap_le dis, Finset.mul_sum _ _ (K * _)]
    gcongr with i; grw [abs_mul, bound N _ (cheap i)]
    exact mul_nonneg hK (size N)
  refine ⟨D, hD, fun a => ?_⟩
  let v (i : Fin R.s) := u (Nat.pair i (a i))
  have free : AlgebraicIndependent k v := ind.comp _ fun _ _ e => Fin.ext (Nat.pair_eq_pair.1 e).1
  have arc : IsArc fun i => (R.sym i).aeval v := ⟨fun i => by simpa [MvPolynomial.map_aeval, v, zero] using R.constantCoeff i, R.independent.map' free⟩
  obtain ⟨M, quot, hq⟩ := exists_quot (glue fun n => (L n).module) (arcIdeal B fun i => (R.sym i).aeval v)
  choose lat E l cls using fun N => valued (h.small N) (h.lifted N 𝓣) (Z := fun n => e⁻¹ * (Z n * Module.finrank k (N.mod.deg (n.1 : ℤ)))) (φ := φ N)
    (hasValues hz _ fun M a b c => (val M N a b c).trans (by simp only [hφ, mul_add, Finset.mul_sum, mul_assoc])) (fun I => ⟨_, small N I⟩) arc hq
  have g N : (E N).E.OnGeneric B β := by
    let ψ := IsFractionRing.liftAlgHom (K := FractionRing (MvPolynomial B.τ k)) (arc.independent.map' inj)
    obtain ⟨N, e, -, isRegular, reg, deep⟩ := (l N).exists_fibre isGeneric (B.horizontal_generic π.I) hh ψ.toRingHom
      (fun x => (ψ.commutes x).trans (Average.algebraMap_laurent x)) fun v =>
        (IsFractionRing.lift_algebraMap (K := FractionRing (MvPolynomial B.τ k)) (arc.independent.map' inj) _).trans (MvPolynomial.aeval_X _ v)
    exact ⟨N, ⟨isRegular, reg.nsmul m, deep.nsmul m⟩, e⟩
  replace lat := eventually_of_mem hG fun g m N => lat N g m
  have left {N N' N'' : Spectator.Sheaf 𝔏} {u : N ⟶ N'} {v : N' ⟶ N''} (s : Sheaf.LeftExact (.Iic b) u v) : Sheaf.LeftExact (.Iic b₀) u v :=
    ⟨s.zero, fun j m => s.inj j (le_trans m le), fun j m => s.exact j (le_trans m le)⟩
  refine ⟨{
    a i := ι (v i)
    inj := inj.comp free.injective
    E := sheafLiftFunctor E
    scalar N x g := by rw [sheafLiftFunctor_map_smul, (l N).scalar, act_one, Average.algebraMap_laurent]
    below N := ⟨fun b x => by rw [(l N).scalar, act_one, Average.algebraMap_laurent], fun i _ => ((l N).eqn ..).trans (congrArg (· • _) (MvPolynomial.comp_aeval_apply v ι _))⟩
    generic := g
    col N := (E N).K
    natural _ := have := (epi_iff quot).2 (hq · |>.epi); Assembled.natural _ _ _
    dense N x m V o A := ?_
    mono i := (GrMod.mono_iff _).1 ((mono_iff_mod (FreydMitchellEmbedding D) _).2 (sheafLiftFunctor_map_injective E lat fun j m => i j (le_trans m le)))
    exact s := sheafLiftFunctor_map_exact E lat (left s)
    onto s := sheafLiftFunctor_map_surjOn E lat ⟨left s.1, fun j m => s.onto j (le_trans m le)⟩ }, fun _ => rfl,
    fun N x m V o A => (cls N x m V o A).trans (by simp only [hφ, Finset.mul_sum _ _ e⁻¹, mul_assoc e⁻¹])⟩
  grw [cls N x m V o, abs_add_le, meet, small, mul_add, add_mul, abs_mul, abs_of_nonneg (𝒞.mass_nonneg A)]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ (𝒞.mass_nonneg A)) le_rfl
  grw [Finset.abs_sum_le_sum_abs, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  grw [← le_size N (n.is_le.trans le')]
  exact le_of_eq (by simp only [abs_mul, abs_of_pos (inv_pos.2 pos), Nat.abs_cast]; ring)

end

end ArthurParameters.Tower
