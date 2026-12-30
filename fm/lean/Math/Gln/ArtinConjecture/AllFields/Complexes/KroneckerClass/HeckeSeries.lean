import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.KatzMeasure.UnitCube
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.KatzMeasure.WeightLimit
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.RestrictionOfScalars
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneMeasure.Defs
noncomputable section
namespace ArtinAllFields.Kron.KroneckerKatzMeasure
open Matrix NumberField Filter Topology ArtinSoluble.Z.K.Ad
open ArtinSoluble.Z.K (Af Pl idem cob box CMTypeData Witt psi schwartz coset gauss herm Induces)
local notation:10000 n "!" => Nat.factorial n
open ArtinSoluble.L.Op (IsThetaAdmissible IsForm frac)
open ArtinSoluble.L.Op.Ker (kr sqf isForm_squareForm herm_squareForm)
open ArtinSoluble.Z.K.Katz (bx pe padicEmb_eq_padicEmbHom padicEmbHom_algebraMap)
open ArtinSoluble.C.Zeta (UnitsAt hecke)
open ArtinSoluble.C.Zeta.MixedLevelCochains (Setup IsFund GlobalUnits)
open ArtinSoluble.C.Zeta.Flip (transform)
open ArtinSoluble.Z.K (padicEmb)
open Zeta.RankOneMeasure (unitCube)
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K]
  {p r : ℕ} [hp : Fact p.Prime] {X : CMTypeData E p} {V Mx : Set (Pl K)} (S : Setup X r V Mx) {u : Fin r → Kˣ} {U : Set (Af K)} {f : Af K → ℂ}

variable (V) in
def dot (x l : K) : Af K := idem V * algebraMap K _ x + idem Vᶜ * algebraMap K _ l

variable (V) in
def testOf (f : Af K → ℂ) (z : K × UnitsAt V) : ℂ := f (dot V (z.2.1 : K)⁻¹ z.1)

variable (V) in
structure IsUnitFn (f : Af K → ℂ) : Prop where
  smooth : IsLocallyConstant f
  compact : HasCompactSupport f
  supp : ∀ y, f y ≠ 0 → y ∈ punct V ∧ ∀ v ∈ V, val v y = 1
  inv : ∀ g ∈ GlobalUnits K, ∀ y, f (dot V g⁻¹.val g * y) = f y

def padicEmbeddingNorm (y : Af K) : ℂ_[p] := ∏ i, padicEmb X.ι (S.σ i) y

def int1 (μ : Set (Af K) → Witt p) : (Af K → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] :=
  integ (fun U => μ (Homeomorph.funUnique Unit (Af K) '' U)) ∘ₗ .funLeft _ _ (Homeomorph.funUnique Unit (Af K))

open Classical in
theorem ev_dot (v) (x l : K) : ev v (dot V x l) = ev v (algebraMap K _ (if v ∈ V then x else l)) := by
  by_cases h : v ∈ V <;> simp [dot, ev_idem, h]

open Classical in
theorem val_dot (v) (x l : K) : val v (dot V x l) = v.valuation K (if v ∈ V then x else l) := by rw [val_eq, ev_dot, ← val_eq, val_alg]

theorem dot_mul (x l x' l' : K) : dot V x l * dot V x' l' = dot V (x * x') (l * l') := ev_ext fun v => by by_cases h : v ∈ V <;> simp [ev_dot, h]
theorem dot_sub (x l x' l' : K) : dot V x l - dot V x' l' = dot V (x - x') (l - l') := by simp only [dot, _root_.map_sub]; ring

theorem IsUnitFn.isInv (h : IsUnitFn V f) : IsInv (testOf V f) := by
  refine ⟨?_, fun g m => funext fun z => Eq.trans (congrArg f (by simp [dot_mul, mul_comm])) (h.inv _ m _)⟩
  have c := (Homeomorph.funUnique Unit (Af K)).isCompact_preimage.2 h.compact
  obtain ⟨m, m0, s⟩ := exists_subset_box c
  have lc : IsLocallyConstant fun z : (Unit → Af K) × (Unit → Af K) => (f (z.1 ()), f (z.2 ())) :=
    (h.smooth.comp_continuous (by fun_prop)).prodMk (h.smooth.comp_continuous (by fun_prop))
  obtain ⟨j, k, le⟩ := ((ArtinSoluble.Z.K.Katz.eventually_forall_mem_box_of_isOpen c (P := fun a b => f (a ()) = f (b ())) (lc {z | z.1 = z.2}) fun _ _ => rfl).and (eventually_ge_atTop m)).exists
  refine ⟨j !, j.factorial_pos, fun x y n v (hv : v ∉ V) => ?_, fun x x' y y' a b => ?_, by simp⟩
  · have := mem_box.1 (s (a := fun _ => dot V (y.1 : K)⁻¹ x) (subset_tsupport f n)) () v trivial
    rw [Pi.zero_apply, sub_zero, val_dot, if_neg hv] at this
    simpa [m0] using mul_le_mul' (ArtinSoluble.C.Zeta.HeckeSeries₂.val_dvd v (Nat.dvd_factorial (by omega) le)) this
  have near : (fun _ => dot V (y.1 : K)⁻¹ x) ∈ bx j fun _ : Unit => dot V (y'.1 : K)⁻¹ x' := mem_box.2 fun _ v _ => by
    rw [dot_sub, val_dot]; split_ifs with hv
    · rw [inv_sub_inv y.1.ne_zero y'.1.ne_zero, map_div₀, _root_.map_mul, y.2 v hv, y'.2 v hv, mul_one, div_one, Valuation.map_sub_swap]; exact b v hv
    · exact a v hv
  simp only [testOf]
  generalize dot V _ x = a, dot V _ x' = b at near ⊢
  by_cases a0 : f a = 0
  · by_cases b0 : f b = 0
    exacts [a0.trans b0.symm, (k (fun _ => b) (subset_tsupport f b0) _ near).symm]
  · exact k (fun _ => a) (subset_tsupport f a0) _ (mem_box_iff₃.2 (mem_box_iff₃.1 near).symm)

theorem mem_above_iff (P : Set (Pl E)) (v : Pl K) : v ∈ above K P ↔ v.under (𝓞 E) ∈ P :=
  ⟨fun ⟨w, m, e⟩ => by rwa [show v.under (𝓞 E) = w from IsDedekindDomain.HeightOneSpectrum.ext e], fun m => ⟨_, m, rfl⟩⟩

theorem padicEmbeddingNorm_spec (hV : V = above K X.conn) :
    Continuous (padicEmbeddingNorm S) ∧ (∀ x l, padicEmbeddingNorm S (dot V x l) = ∏ i, X.ι (S.σ i x)) ∧ ∀ y, (∀ v ∈ V, val v y = 1) → ‖padicEmbeddingNorm S y‖ = 1 := by
  choose w ind using fun i => (existsUnique_induces X.ι (S.σ i)).exists
  have mem (i) : w i ∈ V := hV.superset ((mem_above_iff _ _).2 ⟨_, S.mem i, fun x => ind i (algebraMap _ _ x)⟩)
  choose e c alg le eq using fun i => padicEmb_spec (ind i)
  rw [show padicEmbeddingNorm S = fun y => ∏ i, e i (ev (w i) y) from funext fun y => Fintype.prod_congr _ _ fun i => eq i y]
  refine ⟨continuous_finset_prod _ fun i _ => (c i).comp (continuous_ev _), fun x l => Fintype.prod_congr _ _ fun i => ?_,
    fun y h => (norm_prod _ _).trans (Finset.prod_eq_one fun i _ => ?_)⟩
  · rw [ev_dot, if_pos (mem i)]; exact alg i x
  · have : Valued.v (ev (w i) y) = Valued.v (1 : (w i).adicCompletion K) := (h _ (mem i)).trans (Valuation.map_one _).symm
    simpa using ((le i _ _).2 this.le).antisymm ((le i _ _).2 this.ge)

theorem exists_root (odd : p ≠ 2) {C : ℂ_[p]} {a : Witt p} (u : IsUnit a) (e : C ^ 2 = a) : ∃ c : (Witt p)ˣ, C = c.1 := by
  have n : ‖C‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 <| by
    rw [← norm_pow, e]; exact (ArtinSoluble.Z.K.Witt.norm_le a).antisymm (not_lt.1 fun l => ArtinSoluble.Z.WittSubring.not_isUnit (a := a) l u)
  have m : C ∈ Witt p := ArtinSoluble.Z.K.ResidueDiscCover.Inertia.mem n.le fun g => by
    refine (sq_eq_sq_iff_eq_or_eq_neg.1 (by simpa [← e] using g.fix _ a.2)).resolve_right fun e => odd ?_
    have := g.near n.le
    rw [e, ← neg_add', norm_neg, ← two_mul, norm_mul, n, mul_one] at this
    exact (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 (norm_nat.1 (by exact_mod_cast this))
  rw [← show ⟨C, m⟩ ^ 2 = a from Subtype.ext e, isUnit_pow_iff two_ne_zero] at u
  exact ⟨u.unit, rfl⟩

theorem lin_of_aff {J A : Type} [Fintype J] [DecidableEq J] [CommRing A] {P} {χ : Eˣ →* A} {n c} (h : (aff J P χ).IsCocycle n c) :
    (lin J P χ).IsCocycle n fun s => c (s.map (·, 0)) := by
  have al (s : List (LVx E J)) : (aff J P χ).allowed (s.map (·, 0)) := by simp only [aff, List.forall_mem_map]; simp [along]
  refine ⟨⟨h.nil, fun s _ => (h.dist _ (al s)).mono (Set.subset_univ _), fun s U _ t d => ?_, ?_⟩, fun s l => h.deg _ (by simpa), fun s U _ t => ?_⟩
  · obtain _ | ⟨v, s⟩ := s
    · exact congrFun h.nil U
    exact h.supp _ U (al _) t.univ (d.mono_right fun y m => by simpa [lin, Function.comp_def] using m (v, 0) (by simp))
  · rintro _ ⟨γ, rfl⟩ s U - t
    simpa [Function.comp_def] using h.sym _ (.inl ⟨γ, rfl⟩) _ U (al s) t.univ
  · exact (ArtinSoluble.Z.K.cob_map _ (c · U) s).symm.trans (h.closed _ U (al s) t.univ)

variable {d : ℕ} {χ' : Kˣ →* Witt p} {κ : Kron p d V χ'}

theorem exists_coord (std : IsStd X κ) (u : Fin r → Kˣ) : ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (β : Module.Basis J E K) (h : Af K ≃ₜ (J → Af E)) (χ μ c : _),
    IsQuad X χ ∧ IsKatz X μ ∧ V = above K X.conn ∧ (lin J X.conn χ).IsCocycle (Fintype.card J) c ∧ HasSymbol X.conn μ c ∧
    (∀ x l, h (dot V x l) = pt X.conn (β.traceDual.equivFun x, β.equivFun l)) ∧ Set.MapsTo h (punct V) (punct X.conn) ∧
    (∀ g y, act X.conn (rho β g) (h y) = h (dot V g⁻¹.val g * y)) ∧ ∀ U, IsTest .univ U → unitCube (κ.c _) u U = kuhn c (cubeVertex (rho β) u) (h '' U) := by
  obtain ⟨χ, μ, b, κ₀, q, k, rfl, -, res, sy⟩ := std
  obtain ⟨h, h1, h2, h3, h4⟩ := exists_homeo (Fin 1 × Fin 1) b X.conn
  obtain ⟨β, b1, b2⟩ : ∃ β : Module.Basis ((Fin 1 × Fin 1) × Fin d) E K, (∀ j, β j = b j.2) ∧ ∀ x j, β.repr x j = b.repr x j.2 :=
    ⟨b.reindex ⟨((0, 0), ·), Prod.snd, fun _ => rfl, fun _ => Prod.ext (Subsingleton.elim _ _) rfl⟩, by simp, fun _ _ => b.repr_reindex_apply ..⟩
  let i : Af K ≃ₜ (Fin 1 × Fin 1 → Af K) :=
    ⟨⟨fun a _ => a, (· (0, 0)), fun _ => rfl, fun y => funext fun _ => congrArg y (Subsingleton.elim _ _)⟩, by fun_prop, continuous_apply _⟩
  have gl (g) : restrictScalarsGL₂ b (GeneralLinearGroup.scalar (Fin 1 × Fin 1) g) = rho β g := by
    ext x y
    change Algebra.leftMulMatrix b (diagonal (fun _ => g.1) x.1 y.1) x.2 y.2 = _
    simp only [rho_val, Algebra.leftMulMatrix_eq_repr_mul, b1, b2, Subsingleton.elim x.1 y.1, diagonal_apply_eq]
  have ne (T : Set (Pl E)) (y : Af K) (n : idem (above K T) • y ≠ 0) : idem T • h (i y) ≠ 0 := by
    rw [← h2]; exact fun e => n (congrFun (h.toAddEquiv.map_eq_zero_iff.1 e) (0, 0))
  refine ⟨_, _, _, β, i.trans h.toHomeomorph, χ, μ, _, q, k, rfl, mul_one (Fintype.card ((Fin 1 × Fin 1) × Fin d)) ▸ lin_of_aff (κ₀.cocycle _), sy _,
    fun x l => (h1 (fun _ => x, fun _ => l)).trans (congrArg _ ?_), fun y m => ⟨ne _ y m.1, ne _ y ?_⟩, fun g y => ?_, fun U t => ?_⟩
  · ext j <;> simp [resRat, b1, b2]
  · rw [show above K X.connᶜ = (above K X.conn)ᶜ from Set.ext fun v => by simp only [Set.mem_compl_iff, mem_above_iff]]; exact m.2
  · rw [← gl]
    refine (h3 _ fun _ => y).symm.trans (congrArg h (funext fun a => show _ = _ * y from ?_))
    rw [act, ← _root_.map_inv]
    change (_ • (_ ᵥ* (diagonal fun _ => g⁻¹.val).map _) + _ • ((diagonal fun _ => g.val).map _ *ᵥ _) : _ → Af K) a = _
    simp only [diagonal_map (_root_.map_zero _), Pi.add_apply, Pi.smul_apply, vecMul_diagonal, mulVec_diagonal, smul_eq_mul, dot]; ring
  · rw [unitCube, kuhn_apply, show {y : Fin 1 × Fin 1 → Af K | y (0, 0) ∈ U} = i '' U from (i.image_eq_preimage_symm U).symm]
    simp only [res _, h4 _ (t.image i (Set.mapsTo_univ _ _)), Set.image_image]
    refine (kuhn_map _ _ (κ₀.c _ · _)).trans (Eq.trans (congrArg (kuhn _) (funext fun T => ?_)) (kuhn_map _ _ (κ₀.c _ · _)).symm)
    refine Prod.ext (Prod.ext (gl _) ?_) (by ext <;> simp [restrictScalarsVertex, resRat])
    simp only [restrictScalarsVertex, cubeVertex]; split_ifs
    · exact top_unique fun z _ => Submodule.subset_span ⟨fun _ => β.equivFun.symm z, trivial, funext fun j =>
        (b2 _ j).symm.trans (congrFun (β.equivFun.apply_symm_apply z) j)⟩
    · simp [resRat, Pi.zero_def]

theorem _root_.ArtinAllFields.Kron.IsStd.tendsto_hecke (std : IsStd X κ) (hu : IsFund u) : ∃ C : (Witt p)ˣ, ∀ f, IsUnitFn V f →
    Tendsto (fun j : ℕ => C.1.1 * Units.torsionOrder K * S.val (testOf V f) j !) atTop
      (𝓝 (int1 (unitCube (κ.c _) u) fun y => X.ι (f y) / padicEmbeddingNorm S y)) := by
  classical
  obtain ⟨J, _, _, β, h, χ, μ, c, q, k, hV, hc, sy, h1, h2, h3, h4⟩ := exists_coord std u
  generalize unitCube (κ.c _) u = Θ at h4
  obtain ⟨C, ⟨a, sq⟩, H⟩ := moment_unit_cube_eq_hecke S β q (hV ▸ mem_above_iff _) hu k hc sy
  obtain ⟨C, rfl⟩ := exists_root X.odd ((Group.isUnit a).map χ) sq
  obtain ⟨n1, n2, n3⟩ := padicEmbeddingNorm_spec S hV
  refine ⟨C, ?_⟩
  suffices key : ∀ U, IsTest (punct V) U → IsUnitFn V (U.indicator 1) → Tendsto (fun j : ℕ => C.1.1 * Units.torsionOrder K * S.val (testOf V (U.indicator 1)) j !) atTop
      (𝓝 (int1 Θ (U.indicator fun y => (padicEmbeddingNorm S y)⁻¹))) by
    intro f hf
    have t (a : ℂ) : IsTest (punct V) (f ⁻¹' ({a} \ {0})) :=
      ⟨IsCompact.of_isClosed_subset hf.compact ⟨hf.smooth ({a} \ {0})ᶜ⟩ fun y m => subset_tsupport f m.2, hf.smooth _, fun y m => (hf.supp y m.2).1⟩
    have e (a : ℂ) : (f ⁻¹' ({a} \ {0})).indicator 1 = fun y => (ArtinSoluble.C.Zeta.MixedLevelCochains.isVal a (f y) : ℂ) := funext fun y => by
      by_cases e : f y = a <;> simp [Set.indicator_apply, ArtinSoluble.C.Zeta.MixedLevelCochains.isVal, e]
    have := tendsto_finset_sum (ArtinSoluble.C.Zeta.MixedLevelCochains.finite_range hf.isInv.1).toFinset fun a _ => (key _ (t a) (by
      rw [e]
      exact ⟨hf.smooth.comp fun z => (ArtinSoluble.C.Zeta.MixedLevelCochains.isVal a z : ℂ), hf.compact.mono fun y n z => n (by simp [z]), fun y n => hf.supp y fun z => n (by simp [z]),
        fun g m y => by rw [hf.inv g m]⟩)).const_smul (X.ι a)
    simp only [← LinearMap.map_smul, ← map_sum, e] at this
    refine (this.congr' ((eventually_ge_atTop 3).mono fun j le => ?_)).trans_eq (congrArg _ (congrArg _ (funext fun y => ?_)))
    · simp only [Setup.val, S.hecke_sum hf.isInv.1 (le.trans j.self_le_factorial), map_sum, Finset.sum_div, Finset.mul_sum, _root_.map_mul, smul_eq_mul]
      exact Finset.sum_congr rfl fun a _ => by unfold testOf; ring
    by_cases z : f y = 0
    · simp [z]
    obtain ⟨w, (m : f (dot V (w.1 ()) (w.2 ())) = f y)⟩ := (denseRange_pt (J := Unit) V).exists_mem_open ((hf.smooth {f y}).preimage (continuous_apply ())) ⟨fun _ => y, by simp⟩
    obtain ⟨s1, s2⟩ := hf.supp _ (m.trans_ne z)
    have : f y ∈ Set.range (testOf V f) := ⟨(w.2 (), ⟨.mk0 (w.1 ()) fun e => s1.1 (by simp [dot, e, ← mul_assoc]), fun v hv => by
      simpa [val_dot, hv] using s2 v hv⟩⁻¹), by simpa [testOf] using m⟩
    simp [Set.indicator_apply, z, -Set.mem_range, this, div_eq_mul_inv]
  intro U t hf
  have un (y) (m : y ∈ U) := (hf.supp y (by simp [m])).2
  let i := Homeomorph.funUnique Unit (Af K)
  have t' : IsTest (i ⁻¹' punct V) (i ⁻¹' U) := ⟨i.isCompact_preimage.2 t.1, t.2.preimage i.continuous, fun _ m => t.3 m⟩
  have N : poly X (nm S β) ∘ i.trans h = fun y => om X ^ (r + 1) * padicEmbeddingNorm S (i y) :=
    (denseRange_pt V).equalizer ((continuous_poly _ _).comp (i.trans h).continuous) (by fun_prop) <| funext fun w =>
      show poly X _ (h (dot V (w.1 ()) (w.2 ()))) = _ * padicEmbeddingNorm S (dot V (w.1 ()) (w.2 ())) by rw [h1, n2, poly_norm₂ S β q]
  refine (tendsto_moment (isDist_integ fun U => Θ (i '' U)) t' (n1.comp i.continuous) fun y m => n3 _ (un _ m)).congr' ?_
  filter_upwards [eventually_weight E] with j ⟨w, w2, dv, e⟩
  have H := H w w2 dv _ _ (t.image h h2) (fun g m => Set.ext (h.surjective.forall.2 fun y => by
      rw [image_act, Set.mem_preimage, ← _root_.map_inv, h3, h.injective.mem_set_image, h.injective.mem_set_image,
        ← Set.indicator_eq_one_iff_mem ℂ, hf.inv _ (inv_mem m), Set.indicator_eq_one_iff_mem]))
    ⟨fun x l m v hv => by rw [← h1, h.injective.mem_set_image] at m; simpa [val_dot, hv] using un _ m v hv,
      fun z => by rw [← h1, Set.indicator_image h.injective]; rfl⟩ hf.isInv
  have M := integ_map (μ := fun U => Θ (i '' U)) (μ' := kuhn c (cubeVertex (rho β) u)) (i.trans h) 1
    (show _ ∈ dists (X := J → Af E) (Witt p) (punct X.conn) from kuhn_mem fun s _ _ => hc.dist s trivial) (fun _ m => h2 m) t'
    (continuous_poly X (nm S β ^ w)).continuousOn fun W v => by rw [h4 _ (v.image i (Set.mapsTo_univ _ _)), one_mul, Set.image_image]; rfl
  rw [show poly X (nm S β ^ w) ∘ i.trans h = fun y => (om X ^ (r + 1)) ^ w * (padicEmbeddingNorm S ∘ i) y ^ w from funext fun y =>
    ((MvPolynomial.eval₂_pow ..).trans (congrArg (· ^ w) (congrFun N y))).trans (mul_pow ..), meas_mul,
    show i.trans h '' (i ⁻¹' U) = h '' U from (Set.image_comp h i _).trans (by rw [i.image_preimage]), Subring.coe_one, one_mul] at M
  have ne := pow_ne_zero (r + 1) (omega_ne_zero₃ X)
  rw [e, Nat.add_sub_cancel, ← mul_right_inj' (pow_ne_zero w ne), M.trans H, Setup.val, funext (res_eq S q), show ∏ _ : Fin (r + 1), X.Ω _ = om X ^ (r + 1) from Fin.prod_const _ _]
  generalize om X ^ (r + 1) = z at ne
  rw [pow_succ]; field_simp

end ArtinAllFields.Kron.KroneckerKatzMeasure
