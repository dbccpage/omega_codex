import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.InnerPoints.Basic
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.InnerPoints.InvariantTraces
import Gln.ArtinConjecture.AllFields.GaloisPoints.DualCocycles.TopologicalGenerators
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.InnerPoints
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Ideal.Quotient TrivSqZeroExt Filter
variable {p : ℕ} [Fact p.Prime] {O R : Type} [CommRing O] [IsScal p O] [CommRing R] {D : Setting p} {n : ℕ} (A : D.Cls)

theorem tl_eq_zero_on_ker_cyclotomic [IsLocalRing R] (𝔶 : Ideal R) [q : 𝔶.IsPrime] [IsCNL (R ⧸ 𝔶)] (S : D.K.Lev) {ι : Type} [Fintype ι] {u} (hu : u ∉ 𝔶) (b : ι → D.K.ε.ker) (c) :
    ∀ᶠ T in far A, ∀ (B : Type) [CommRing B] [IsCNL B] [IsDomain B] [Algebra R B] (r : D.K.G →* Mat n (DualNumber B)),
      Function.Surjective (algebraMap R B) → RingHom.ker (algebraMap R B) ≤ 𝔶 → IsCont B (fun g => tl (r g)) → (∀ g : D.K.G, ↑g ∈ EisensteinLadder.pKer T → r g = 1) →
      (∀ g, (rr u b c g fun x => fs (r x)) = 0) →
      (∀ v : TamePrime D.K, v.1 ∉ S.primes → ∃ η : Fin (n + 1) → R, (∀ i, η i ∈ 𝔶) ∧ r (tau v.1) = 1 + ∑ i, algebraMap R (DualNumber B) (η i) • (r (frob v.1) - 1) ^ i.1) →
      (∀ v : TamePrime D.K, v.1 ∈ T.primes → tl (r (frob v.1)) = 0) → ∀ g : D.K.ε.ker, tl (r g) = 0 := by
  have cl (τ : D.K.ε.ker → 𝔶.ResidueField) (h : IsCont R τ) (a) : IsClosed {g | τ g = a} := ((Det.isCont_surj (B := R ⧸ 𝔶) mk_surjective).1 h).isClosed_eq (.const a)
  filter_upwards [far_detects A S b c (mt Ideal.algebraMap_residueField_eq_zero.1 hu) (cl · · 0), far_isLevel] with T H lv B _ _ _ _ r sj le cont ker rel chart fr g₀
  by_contra ne
  have : IsNoetherian R B := isNoetherian_def.2 fun N => by
    rw [← N.span_eq, ← Submodule.restrictScalars_span R B sj]; exact (IsNoetherian.noetherian _).restrictScalars_of_surjective sj
  let J : Ideal B := Submodule.span B (.range fun g : D.K.ε.ker => tl (r g))
  let τ (g : D.K.ε.ker) : J := ⟨tl (r g), Submodule.subset_span ⟨g, rfl⟩⟩
  let val : J →ₗ[R] B := J.subtype.restrictScalars R
  have : Module.Finite R J := .of_injective val Subtype.val_injective
  have := (Module.mem_support_iff_nontrivial_residueField_tensorProduct (M := J) ⟨𝔶, q⟩).1 (Module.mem_support_iff'.2 ⟨τ g₀, fun a m e =>
    m (le ((mul_eq_zero_iff_right ne).1 ((Algebra.smul_def _ _).symm.trans (congrArg Subtype.val e))))⟩)
  have := (LinearMap.liftBaseChangeEquiv (R := R) (M := J) (N := 𝔶.ResidueField) 𝔶.ResidueField).toEquiv.nontrivial
  obtain ⟨l, nz⟩ := exists_ne (0 : J →ₗ[R] 𝔶.ResidueField)
  have cont : IsCont R fun g => l (τ g) := ((Det.isCont_surj sj).2 (.of_injective (h := τ) J.subtype J.injective_subtype (cont.comp continuous_subtype_val))).map l
  have conj (x : D.K.G) g : l (τ (MulAut.conjNormal x g)) = l (τ g) := congrArg l <| Subtype.ext <| show tl (r (x * g * x⁻¹)) = tl (r g) by
    rw [tl_eq_trace_snd, map_mul, Matrix.trace_mul_comm, ← map_mul, inv_mul_cancel_left, tl_eq_trace_snd]
  have ker (x : D.K.ε.ker) (m : x.1.1 ∈ EisensteinLadder.pKer T) g : l (τ (g * x)) = l (τ g) := by simp [τ, ker x m]
  refine nz (LinearMap.ext_on_range (v := τ) ?_ (congrFun (H (fun g => l (τ g)) ⟨cont, conj,
    (eventually_ge_atTop T).mono fun _ h x m => ker x (EisensteinLadder.pKer_anti le_rfl h m), unr_of_tau S _ (cl _ cont) conj ker fun v t s => ?_, fun g h => ?_⟩
    fun v t d m => by rw [show τ ⟨frob v, m⟩ = 0 from Subtype.ext (fr ⟨v, d.not_wild⟩ t), map_zero])))
  · rw [← Submodule.restrictScalars_span R B sj, (Submodule.span_range_subtype_eq_top_iff J _).2 rfl]; rfl
  · have d : Deep v := deep_of_mem ((lv.1.mem _ (T.mem_primes.1 t)).resolve_left fun w => s (Wild.mem w S))
    obtain ⟨η, m, e⟩ := chart ⟨v, d.not_wild⟩ s
    have mem (i : ℕ) : ∀ g : D.K.ε.ker, tl (r g * (r (frob v) - 1) ^ i) ∈ J := by
      induction i with
      | zero => intro g; rw [pow_zero, mul_one]; exact (τ g).2
      | succ i ih => intro g; simpa [pow_succ', sub_mul, mul_sub, mul_assoc] using J.sub_mem (ih (g * ⟨_, eps_deep d (frob_mem v)⟩)) (ih g)
    refine ⟨d, fun k g => ?_⟩
    rw [show τ (g * ⟨tau v, k⟩) = τ g + ∑ i, η i • (⟨_, mem i g⟩ : J) from Subtype.ext (by simp [τ, e, mul_add, Finset.mul_sum]), map_add, map_sum,
      Finset.sum_eq_zero fun i _ => by rw [map_smul, Algebra.smul_def, Ideal.algebraMap_residueField_eq_zero.2 (m i), zero_mul], add_zero]
  · have z g : fs (rr u b c g fun x => r x) = 0 := (linearMap_auxCombination u b c ((fs (ι := Fin (n + 1)) (A := B)).toLinearMap.restrictScalars R) g _).trans (rel g)
    simp only [← linearMap_auxCombination u b c l]
    refine (congrArg l ((val.map_eq_zero_iff Subtype.val_injective).1 ?_)).trans (map_zero l)
    refine .trans ?_ (show (tl ∘ₗ .mulRight B (rr u b c h fun x => r x)).restrictScalars R (rr u b c g fun x => r x) = 0 by simp [tangentTrace_apply, dualNumberSndMatrix_mul, z])
    simp only [linearMap_auxCombination]
    exact congrArg _ (funext fun x => .trans (by simp [val, τ]) (linearMap_auxCombination u b c ((tl ∘ₗ .mulLeft B (r x)).restrictScalars R) h _).symm)

theorem cont_snd {G : Type} [TopologicalSpace G] [IsLocalRing R] [IsLocalRing (DualNumber R)] {f : G → DualNumber R} (h : IsCont (DualNumber R) f) :
    IsCont R fun g => (f g).snd := by
  have key (m : ℕ) : ∀ x ∈ maximalIdeal (DualNumber R) ^ (m + 1), x.fst ∈ maximalIdeal R ^ (m + 1) ∧ x.snd ∈ maximalIdeal R ^ m := by
    induction m with
    | zero => simp [isUnit_iff_isUnit_fst]
    | succ m ih =>
      intro x h
      rw [pow_succ] at h
      refine Submodule.mul_induction_on h (fun a x b y => ?_) fun _ _ x y => ⟨add_mem x.1 y.1, add_mem x.2 y.2⟩
      have y : b.fst ∈ maximalIdeal R := mt isUnit_iff_isUnit_fst.2 y
      exact ⟨Ideal.mul_mem_mul (ih a x).1 y, add_mem (Ideal.mul_mem_right _ _ (ih a x).1) (Ideal.mul_mem_mul (ih a x).2 y)⟩
  exact isCont_self_iff.2 fun m g => (isCont_self_iff.1 h (m + 1) g).mono fun _ x => (key m _ x).2

theorem finite_span {G M : Type} [AddCommGroup M] [Module R M] [Module.Finite R M] {x : G → M} {u : R} (h : ∀ m : M, u • m ∈ Submodule.span R (.range x)) :
    ∃ (ι : Type) (_ : Fintype ι) (b : ι → G), ∀ m, ∃ c : ι → R, ∑ i, c i • x (b i) = u • m := by
  classical
  obtain ⟨s, e⟩ := Module.Finite.fg_top (R := R) (M := M)
  obtain ⟨t, a, l⟩ := Submodule.subset_span_finite_of_subset_span (R := R) (s := .range x) (t := s.image (u • ·)) (by rw [Finset.coe_image]; exact Set.image_subset_iff.2 fun m _ => h m)
  choose b hb using fun i : t => a i.2
  refine ⟨t, inferInstance, b, fun m => (Submodule.mem_span_range_iff_exists_fun R).1 ?_⟩
  suffices u • m ∈ Submodule.span R (t : Set M) by simpa [hb]
  exact (Submodule.span_le (p := (Submodule.span R (t : Set M)).comap (u • LinearMap.id))).2 (fun _ k => l (Finset.mem_image_of_mem _ k)) (e.ge (Submodule.mem_top (x := m)))

variable {A} {𝔶 : Ideal (𝒰 O D.K n)}

theorem far_trace (y : IsBase A 𝔶) : ∀ᶠ S in far A, ∀ 𝔭 : Ideal _, 𝔭.IsPrime → sols O n S ≤ 𝔭 → 𝔭 ≤ 𝔶 → ∀ d ∈ Tan (mkₐ O 𝔭) (sols O n S),
    (∀ v i, d ((uS O _ n).η v i) = 0) → (∀ v : TamePrime D.K, v.1 ∈ S.primes → d ((uS O _ n).mat (frob v.1)).trace = 0) → ∀ g : D.K.ε.ker, d ((uS O _ n).mat g.1).trace = 0 := by
  obtain ⟨S₀, l₀⟩ := y.level
  replace l₀ : sols O n S₀.1 ≤ 𝔶 := (le_sup_left.trans le_sup_left).trans l₀
  have := y.prime
  have := Smo.isCompleteNoetherianLocal_quotient_of_le l₀ le_rfl y.prime
  obtain ⟨u, hu, sp⟩ := exists_span y.prime y.spans
  obtain ⟨ι, _, b, sp⟩ := finite_span sp
  choose c hc using fun g : D.K.ε.ker => sp ((uS O _ n).x g.1).y
  filter_upwards [tl_eq_zero_on_ker_cyclotomic (n := n) A 𝔶 S₀.1 hu b c] with S H 𝔭 q l le d hd η fr
  have := Smo.isCompleteNoetherianLocal_quotient_of_le l le_rfl q
  have := FlaggedLoci.isCNL_dualNumber (B := _ ⧸ 𝔭)
  have := FlaggedLoci.local_mk (O := O) 𝔭
  obtain ⟨φ, _, h₁, h₂⟩ := FlaggedLoci.exists_dual hd
  have k : sols O n S ≤ RingHom.ker φ.toRingHom := fun r m => TrivSqZeroExt.ext ((h₁ r).trans (eq_zero_iff_mem.2 (l m))) ((h₂ r).trans (hd.2 r m))
  have tr g : d ((uS O _ n).mat g).trace = tl (rep k g) := by rw [← h₂, tl_eq_trace_snd, AddMonoidHom.map_trace]; rfl
  simp only [tr] at fr ⊢
  refine H (_ ⧸ 𝔭) (rep k) mk_surjective (Ideal.mk_ker.trans_le le) ?_ (fun _ => rep_ker k) (fun g => ?_)
    (fun v s => ⟨(uS O _ n).η v, fun i => eq_zero_iff_mem.1 (congrFun ((sol_mk l₀).η_zero v s) i), ?_⟩) fr
  · exact (IsCont.sum .univ fun i _ => cont_snd (((sols_le_ker φ).1 k).rep.cont (.y i i))).congr fun g => by rw [← tr]; simp [ElementCoordinate.val, h₂, Matrix.trace, Sol.mat, toMat_apply]
  · have e g : fs (rep k g) = ((Algebra.linearMap (𝒰 O D.K n) (_ ⧸ 𝔭)).mapMatrix ∘ₗ toMatLin (uS O _ n).t) ((uS O _ n).x g).y := Matrix.ext fun _ _ => h₁ _
    simp only [e, ← linearMap_auxCombination]; rw [rr, hc, sub_self, map_zero]
  · have e i : φ.toRingHom ((uS O _ n).η v i) = algebraMap _ _ ((uS O _ n).η v i) := TrivSqZeroExt.ext (h₁ _) ((h₂ _).trans (η v i))
    simp only [rep_chart k v, e]

theorem exists_dec (g : D.K.G) : ∃ v ∉ DistinguishedWildPrimes D, ∃ x : Dec v.1, x.1⁻¹ * g ∈ D.K.ε.ker := by
  obtain ⟨c, hc, v, e⟩ : ∃ c, D.sgn c = -1 ∧ ∃ v : D.K.Prime, v.place = D.B.place c := by
    obtain ⟨c, e⟩ := D.sgn_onto (-1)
    exact ⟨c * (D.K.mover (D.B.place c))⁻¹, by rw [map_mul, map_inv, D.sgn_F _ (D.K_le_F (D.K.mover_mem _)), e, inv_one, mul_one], D.K.prime (D.B.place c),
      by rw [D.B.place_mul, inv_inv, Fld.mover_smul]⟩
  obtain ⟨s, m, k⟩ := (D.eps_loc c _).1 (D.K_mu g g.2)
  refine ⟨⟨v, show v.place ∈ _ from e ▸ D.B.place_mem c⟩, show v.place ∉ D.V by rw [e, D.place_mem_V, hc]; decide,
    ⟨⟨_, D.dec_mem_K c m⟩, show _ ∈ v.place.D from e ▸ D.B.mem_D.2 ⟨s, rfl⟩⟩, by simp [Fld.ε, k]⟩

theorem charpoly_const {B : Type} [CommRing B] [IsDomain B] [CharZero B] [Algebra O B] {f : 𝒰 O D.K n →ₐ[O] B} {S} (l : sols O n S ≤ RingHom.ker f)
    (ht : ∀ j, f ((uS O _ n).t j) ≠ 0) {u} (hu : f u ≠ 0)
    (sp : ∀ m : Mat n (𝒰 O D.K n), u • m ∈ Submodule.span (𝒰 O D.K n) (.range fun g : D.K.ε.ker => ((uS O _ n).x g.1).y))
    {d} (hd : d ∈ Tan f (sols O n S)) (ker : ∀ g : D.K.ε.ker, d ((uS O _ n).mat g.1).trace = 0)
    (dec : ∀ v ∉ DistinguishedWildPrimes D, ∀ g : Dec v.1, d ((uS O _ n).mat g.1).trace = 0) (g i) : d (((uS O _ n).mat g - 1).charpoly.coeff i) = 0 := by
  obtain ⟨k, _, _, _⟩ : ∃ (k : Type) (_ : Field k) (_ : Algebra B k), IsFractionRing B k := ⟨FractionRing B, inferInstance, inferInstance, inferInstance⟩
  have := charZero_of_injective_algebraMap (IsFractionRing.injective B k)
  have := RingHom.ker_isPrime f
  obtain ⟨φ, lφ, h₁, h₂⟩ := exists_ringHom_dualNumber hd (algebraMap B k)
  rw [inf_of_le_left l] at lφ
  have tr {g} (z : d ((uS O _ n).mat g).trace = 0) : tl (rep lφ g) = 0 := by rw [tl_eq_trace_snd, rep_apply, RingHom.mapMatrix_apply, ← AddMonoidHom.map_trace, h₂, z, map_zero]
  obtain ⟨v, hv, x, m⟩ := exists_dec g
  have := twist (rep lφ) (span_top ((fstHom k k k).toRingHom.comp φ) (t := (uS O _ n).t) (by simpa [h₁] using wt_notMem (𝔭 := RingHom.ker f) ht)
    (by simpa [h₁] using hu) sp) (fun g m => tr (ker ⟨g, m⟩)) (g := x.1) (fun j => tr (dec v hv (x ^ j))) m i
  rw [mul_inv_cancel_left, rep_apply, ← map_one φ.mapMatrix, ← map_sub, RingHom.mapMatrix_apply, Matrix.charpoly_map] at this
  simpa [h₂] using this

end ArtinAllFields.EF.RankInduction₂.InnerPoints
