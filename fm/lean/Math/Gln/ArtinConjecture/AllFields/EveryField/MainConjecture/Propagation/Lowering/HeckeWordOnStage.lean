import Gln.ArtinConjecture.AllFields.PatchedComplexes.RankOne.DegreeZeroOperators
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InducedModules
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Projectors.PolynomialAction
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.MainConjecturePropagation.Lw
open CategoryTheory _root_.ArtinAllFields.Cx _root_.ArtinAllFields.Ch _root_.ArtinAllFields.Zeta _root_.ArtinAllFields.Zeta.RankOneChains
open Sh (Oper functionChainComplex)
variable {p N : ℕ} [hp : Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] (X : Side p K) {S : Set (Pl K)}

def geo {H : Type*} [Ring H] (m : ℕ) (τ r : H) : H := ∑ i ∈ .range m, τ ^ i * r ^ (m - 1 - i)

theorem map_geo {H H' F : Type*} [Ring H] [Ring H'] [FunLike F H H'] [RingHomClass F H H'] (f : F) (m τ r) : f (geo m τ r) = geo m (f τ) (f r) := by simp [geo]

omit hp in
theorem supp_empty : X.IsSupp S ∅ := by simp [Side.IsSupp]

def onAlg (π : Submodule R (GA K N → W)) : Oper N R X S →ₐ[R] CategoryTheory.End (functionChainComplex X S π ∅) := by
  refine ⟨⟨⟨⟨(·.on π ∅), ?_⟩, ?_⟩, ?_, ?_⟩, ?_⟩ <;> intros <;> simp only [Oper.on, dif_pos (supp_empty X)] <;> rfl

def lat (v : Pl K) : GA K 1 := ArtinAllFields.Cx.diag fun _ => (unif v)⁻¹

theorem sup_le_sup (lev : IsLev p S) : latOne p (wild p K) ⊔ X.emb.range ≤ latOne p S ⊔ X.emb.range :=
  sup_le_sup_right (fun _ m => (RankOneChains.LatticeCoefficients.mem_latOne X lev).2 fun v n =>
    (RankOneChains.LatticeCoefficients.mem_latOne X { finite := lev.finite.subset lev.wild, wild := le_rfl }).1 m v fun w => n (lev.wild w)) _

theorem exists_primes : ∃ (m : ℕ) (V : List (Pl K)), ¬ p ∣ m ∧ (∀ v ∈ V, v ∉ wild p K) ∧ ∀ {S}, IsLev p S →
    (∀ v ∉ S, ∃ w ∈ V, (lat w)⁻¹ * lat v ∈ latOne p S ⊔ X.emb.range) ∧
    ((∃ m, ¬ p ∣ m ∧ ∀ x : (Af K)ˣ, ∃ a, IsSUnit S (x ^ m * princ a)) → ∀ g : GA K 1, g ^ m ∈ latOne p S ⊔ X.emb.range) := by
  have := finite_pic X (wild p K)
  obtain ⟨e, m, nd, eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.card_pos (α := Pic X (wild p K))).ne' p hp.out.ne_one
  obtain ⟨V, le, b⟩ := Set.exists_subset_bijOn (wild p K)ᶜ fun v => (lat v : Pic X (wild p K))
  have fin : V.Finite := .of_finite_image (Set.toFinite _) b.injOn
  have nm (H : Subgroup (GA K 1)) : H.Normal := ⟨fun a m g => by
    obtain ⟨a, rfl⟩ := Zeta.RankOneMeasure.scl_surjective a
    obtain ⟨g, rfl⟩ := Zeta.RankOneMeasure.scl_surjective g
    rwa [← map_inv, ← map_mul, ← map_mul, mul_inv_cancel_comm]⟩
  refine ⟨m, fin.toFinset.toList, nd, fun v k => le (by simpa using k), fun {S} lev => ⟨fun v n => ?_, fun ⟨m', nd', h⟩ g => ?_⟩⟩
  · obtain ⟨w, k, e⟩ := b.surjOn ⟨v, fun w => n (lev.wild w), rfl⟩
    exact ⟨w, by simpa, sup_le_sup X lev (QuotientGroup.eq.1 e)⟩
  have iff (k : ℕ) : g ^ k ∈ latOne p S ⊔ X.emb.range ↔ orderOf (g : Pic X S) ∣ k := by
    rw [orderOf_dvd_iff_pow_eq_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  obtain ⟨a, u⟩ := h (X.cls g)
  have d := (iff m').1 ((mul_mem_cancel_right (Subgroup.mem_sup_right (S := latOne p S) (T := X.emb.range) ⟨Zeta.RankOneMeasure.scale₃ a, rfl⟩)).1 (Subgroup.mem_sup_left ((RankOneChains.LatticeCoefficients.mem_latOne X lev).2 (by
    rwa [map_mul, map_pow, X.cls_emb, Zeta.RankOneMeasure.det_scalar₂]))))
  exact (iff m).2 ((hp.out.coprime_pow_of_not_dvd (m := e) fun k => nd' (k.trans d)).dvd_of_dvd_mul_left
    (eq ▸ (iff _).1 (sup_le_sup X lev (Subgroup.pow_index_mem _ g))))

theorem gens_of_surj {G P : Type} [Fintype G] [Fintype P] [DifferentialGrading W] (h : IsDifferentialGraded R W) {σ : G → P} (su : Function.Surjective σ) (w : P → W) (m : ∀ c, w c ∈ DifferentialGrading.X 0)
    (sp : ∀ y, ∃ (r : P → R) (z : W), h.val 0 y = ∑ c, r c • w c + d z) : ∃ g : G → h.cx.X 0, ∀ y, ∃ r : G → R, y - ∑ j, r j • g j ∈ CyclicPatchedModules.boundary₂ h.cx ⊥ 0 := by
  obtain ⟨g, hg⟩ : ∃ g : P → h.cx.X 0, ∀ c, h.val 0 (g c) = w c := ⟨fun c => ⟨w c, m c⟩, fun _ => rfl⟩
  refine ⟨g ∘ σ, fun y => ?_⟩
  obtain ⟨r, z, e⟩ := sp y
  have := (Submodule.mem_span_range_iff_exists_fun R (v := g)).2 ⟨r, rfl⟩
  rw [← su.range_comp, Submodule.mem_span_range_iff_exists_fun] at this
  refine this.imp fun r' k => ?_
  have e : d z = h.val 0 (y - ∑ c, r c • g c) := by simp [e, hg]
  rw [k]
  refine Submodule.mem_sup_left ⟨⟨h.part 1 z, h.part_mem 1 z⟩, h.val_injective ((h.val_d (i := 0 - 1) (j := 0) (by omega) _).trans ((h.d_part 1 z).trans ?_))⟩
  rw [e]
  exact h.part_self (h.val_mem (i := 0) _)

variable [Algebra ℤ_[p] R] {χ : (Af K)ˣ →* Rˣ}

theorem exists_gens {G : Type} [Fintype G] (ι : G ≃ Pic X (wild p K)) (ok : Ok p S χ) {Ψ} (e : Ψ = X.one S χ) (h : IsDifferentialGraded R (Sys.Ch Ψ)) :
    ∃ g : G → h.cx.X 0, ∀ y, ∃ r : _ → R, y - ∑ j, r j • g j ∈ CyclicPatchedModules.boundary₂ h.cx ⊥ 0 := by
  subst e
  have := finite_pic X S
  have := Fintype.ofFinite (Pic X S)
  have su : Function.Surjective fun c : Pic X (wild p K) => (c.out : Pic X S) := by
    rintro ⟨g⟩
    exact ⟨g, QuotientGroup.eq.2 (sup_le_sup X ok.lev (QuotientGroup.eq.1 (QuotientGroup.out_eq' _)))⟩
  exact gens_of_surj h (su.comp ι.surjective) (fun c : Pic X S => gen X S χ c.out [default]) (fun _ => Sys.of_mem rfl) (Pat.RankOne₂.exists_sum X ok h)

theorem mem_nullHomotopic_of_homologyMap_eq_zero (ok : Ok p S χ) {Ψ} (e : Ψ = X.one S χ) (h : IsDifferentialGraded R (Sys.Ch Ψ)) {f : h.cx ⟶ h.cx} (z : ∀ y, (HomologicalComplex.homologyMap f 0).hom y = 0) :
    f ∈ Pat.RankOne₂.NullMapsInDegree _ _ ⊥ 0 := by
  subst e
  have := RankOneChains.projective X ok
  have : Module.Projective R (h.cx.X 0) := .of_split (h.val 0) ((h.part 0).codRestrict (h.term 0) (h.part_mem 0))
    (LinearMap.ext fun x => h.val_injective (h.part_self (h.val_mem x)))
  have := Pat.RankOne₂.cx_pos h (k := 0 + 1) (by omega)
  obtain ⟨q, -, ex, nat⟩ := Sh.OperatorProjectors.exists_cls 0 h.cx ((ModuleCat.isZero_of_subsingleton _).eq_of_tgt _ _)
  obtain ⟨a, e⟩ := Pat.RankOne₂.exists_lift (f.f 0).hom (CyclicPatchedModules.dif h.cx (0 - 1) 0) fun y => (ex _).1 ((nat f y).trans (z _))
  refine ⟨a, 0, ?_⟩
  rw [Submodule.bot_smul, Submodule.mem_bot, LinearMap.zero_comp, sub_zero, sub_eq_zero]
  exact LinearMap.ext fun x => (e x).symm

theorem exists_rep (ok : Ok p S χ) {Ψ} (e : Ψ = X.one S χ) (h : IsDifferentialGraded R (Sys.Ch Ψ)) : ∃ ρ : Representation R (GA K 1) (h.cx.homology 0),
    (∀ v ∉ S, Sh.OperatorProjectors.hAlg 0 h.cx (h.toHom h (hecke v 1 Ψ)) = -ρ (lat v)) ∧ ∀ g ∈ latOne p S ⊔ X.emb.range, ∃ a, ρ g = algebraMap R _ (χ a) := by
  subst e
  have H := isHom_tr X ok
  have one {g} (m : g ∈ latOne p S) : h.toHom h (tr X S χ g) = 𝟙 _ := h.toHom_eq h (H g) fun _ _ => (RankOneChains.LatticeCoefficients.tr_lat X ok m _).symm
  let T : GA K 1 →* CategoryTheory.End h.cx := ⟨⟨fun g => h.toHom h (tr X S χ g), one (one_mem _)⟩, fun a b =>
    (congrArg (h.toHom h) (LinearMap.ext fun x => (RankOneChains.LatticeCoefficients.tr_tr X ok a b x).symm)).trans (h.toHom_comp h h (H b) (H a))⟩
  refine ⟨(Sh.OperatorProjectors.hAlg 0 h.cx).toMonoidHom.comp T, fun v n => ?_, fun g m => ?_⟩
  · rw [hecke_eq X ok n, if_neg one_ne_zero, if_pos rfl]
    exact (congrArg (Sh.OperatorProjectors.hAlg 0 h.cx) (h.toHom_eq h (f := -tr X S χ (lat v)) (a := -T (lat v)) (H _).neg
      fun i x => congrArg Neg.neg (h.val_toHom h (H _) x))).trans (map_neg _ _)
  have m : g ∈ Subgroup.closure ((latOne p S : Set (GA K 1)) ∪ (X.emb.range : Subgroup (GA K 1))) := by rwa [← Subgroup.sup_eq_closure]
  have base (g) (m : g ∈ latOne p S ∨ g ∈ X.emb.range) : ∃ a, Sh.OperatorProjectors.hAlg 0 h.cx (T g) = algebraMap R _ (χ a) := by
    obtain m | ⟨γ, rfl⟩ := m
    · exact ⟨1, by rw [show T g = 1 from one m]; simp only [map_one, Units.val_one]⟩
    obtain ⟨k⟩ := h.homotopy h (a := T (X.emb γ)) (b := (χ (part S (princ γ.det)) : R) • 𝟙 _) (tr_emb X ok γ) (fun _ => h.val_toHom h (H _)) fun _ _ => rfl
    exact ⟨_, (congrArg ModuleCat.Hom.hom (k.homologyMap_eq 0)).trans ((Sh.OperatorProjectors.hAlg 0 h.cx).commutes _)⟩
  exact Subgroup.closure_induction'' (p := fun g _ => ∃ a, Sh.OperatorProjectors.hAlg 0 h.cx (T g) = algebraMap R _ (χ a)) base
    (fun g m => base _ (m.imp inv_mem inv_mem)) (base 1 (.inl (one_mem _)))
    (fun _ _ _ _ ⟨a, i⟩ ⟨b, j⟩ => ⟨a * b, by simp only [map_mul, i, j, Units.val_mul]⟩) m

theorem exists_roots {M : Type} [AddCommGroup M] [Module R M] (ρ : Representation R (GA K 1) M) {L : Subgroup (GA K 1)} {m e : ℕ} (nd : ¬ p ∣ m)
    (ord : ∀ a, χ a ^ p ^ e = 1) (nil : ∀ a, IsNilpotent ((χ a : R) - 1)) (sc : ∀ g ∈ L, ∃ a, ρ g = algebraMap R _ (χ a)) (pw : ∀ g, g ^ m ∈ L) :
    ∃ a : Pl K → (Af K)ˣ, ∀ (V : List (Pl K)) v, (∃ w ∈ V, (lat w)⁻¹ * lat v ∈ L) → ∀ z,
      (V.map fun w => geo m (ρ (lat w)) (algebraMap R _ (χ (a w)))).prod z ∈ Module.End.maxGenEigenspace (-ρ (lat v)) (-1) := by
  have root (w) : ∃ a, ρ (lat w) ^ m = algebraMap R _ (χ a) ^ m := by
    obtain ⟨a, h⟩ := sc _ (pw (lat w))
    obtain ⟨k, j⟩ := exists_pow_eq_self_of_coprime ((hp.out.coprime_pow_of_not_dvd nd).coprime_dvd_right (orderOf_dvd_of_pow_eq_one (ord a)))
    exact ⟨a ^ k, by rw [← map_pow, h, ← map_pow, ← Units.val_pow_eq_pow_val, map_pow χ, pow_right_comm, j]⟩
  choose a root using root
  use a
  rintro V v ⟨w, mem, k⟩ z
  have cm (g) : Commute (ρ (lat w)) (ρ g) := by
    obtain ⟨g, rfl⟩ := Zeta.RankOneMeasure.scl_surjective g
    obtain ⟨g', e⟩ := Zeta.RankOneMeasure.scl_surjective (lat w)
    exact e ▸ ((Commute.all g' g).map _).map ρ
  have kill : (ρ (lat w) - algebraMap R _ (χ (a w))) * (V.map fun w => geo m (ρ (lat w)) (algebraMap R _ (χ (a w)))).prod = 0 := by
    induction mem with
    | head V => rw [List.map_cons, List.prod_cons, ← mul_assoc, geo, (Algebra.commute_algebraMap_right _ _).mul_geom_sum₂, root, sub_self, zero_mul]
    | tail u _ ih =>
      rw [List.map_cons, List.prod_cons, Commute.left_comm, ih, mul_zero]
      exact .sub_left (.sum_right _ _ _ fun _ _ => ((cm _).pow_right _).mul_right ((Algebra.commute_algebraMap_right _ _).pow_right _))
        (Algebra.commute_algebraMap_left _ _)
  replace kill := LinearMap.congr_fun kill z
  rw [Module.End.mul_apply] at kill
  generalize (List.prod _ : Module.End R M) z = u at kill ⊢
  have kill : ρ (lat w) u = (χ (a w) : R) • u := sub_eq_zero.1 kill
  obtain ⟨b, hb⟩ := sc _ k
  have eig : (-ρ (lat v) - (-1 : R) • 1) u = -((χ (b * a w) : R) - 1) • u := by
    rw [← mul_inv_cancel_left (lat w) (lat v), map_mul, hb]; simp [kill]; module
  obtain ⟨n, hn⟩ := (nil (b * a w)).neg
  refine (Module.End.mem_maxGenEigenspace ..).2 ⟨n, Eq.trans ?_ ((congrArg (· • u) hn).trans (zero_smul R u))⟩
  clear hn
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Module.End.mul_apply, eig, map_smul, ih, pow_succ', mul_smul]

end ArtinAllFields.EF.MC.MainConjecturePropagation.Lw
