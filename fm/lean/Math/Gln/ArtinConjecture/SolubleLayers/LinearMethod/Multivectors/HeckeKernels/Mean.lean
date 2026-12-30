import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.HeckeKernels.DeeperLevel
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.HeckeKernels.Unimodularity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.NewVectorLines.Projection
noncomputable section
open Matrix Filter Topology NumberField
namespace ArtinSoluble.L.Multivectors.HeckeKernels
open Op hiding Level
open Op.AdelicRules
open Z.K (cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK finitePlaceInclusion₂ cpt)
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ Qb} [NumberField K] {N : ℕ} {S : Set (RamanujanSelberg.Pl K)} {f : Subgroup (FiniteAdelicGeneralLinear₂ K N) → Chain K N}
  {B : Base p} {𝔰 : Fam.Source B} [Algebra B.F₀ K] {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)]
  {X : Frame 𝔰.Q K 𝒦} {𝒱 : Loc.Weight N} {U U' : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {hU : IsNeat U} {hU' : IsNeat U'} {ϰ : U →* ℂ_[p]ˣ} {ϰ' : U' →* ℂ_[p]ˣ}
  {Λ : ∀ v, Line (𝒦 v) N} {k : Kern K 𝒦 𝒱} {v : P} {s : Bool} {η : AdelicCochain K N ℂ_[p] (AllEmbeddings 𝒦 → 𝒱.d)} {c : ℕ}

theorem conj_lim (g : GL (Fin N) (𝒦 v)) : Tendsto (g * · * g⁻¹) (𝓝 1) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (by simp)

variable (X 𝒱 v Λ) in
def smooth : Submodule ℂ_[p] (Kern K 𝒦 𝒱) where
  carrier := {k | ∀ s, (∀ᶠ g in 𝓝 1, km X 𝒱 s (atP X v g) k = k) ∧ ∀ w ≠ v, ∀ g : (Λ w).J, km X 𝒱 s (atP X w g) k = ((Λ w).ϰ g).1 • k}
  zero_mem' _ := ⟨.of_forall fun _ => LinearMap.map_zero _, fun _ _ _ => (LinearMap.map_zero _).trans (smul_zero _).symm⟩
  add_mem' a b s := ⟨by filter_upwards [(a s).1, (b s).1] with g a b; rw [LinearMap.map_add, a, b], fun w n g => by rw [LinearMap.map_add, (a s).2 w n, (b s).2 w n, smul_add]⟩
  smul_mem' r _ a s := ⟨(a s).1.mono fun g a => by rw [LinearMap.map_smul, a], fun w n g => by rw [LinearMap.map_smul, (a s).2 w n, smul_comm]⟩

variable (X v Λ s k) in
def mn : Kern K 𝒦 𝒱 := (Λ v).mean fun g => km X 𝒱 s (atP X v g) k

theorem shift_cap (f g) : shift X g (capBilinearMap f η k) = capBilinearMap f η (km X 𝒱 true g k) := by
  funext s a
  obtain ⟨n, m, s', t, a', -, e⟩ := exists_cap_eq f s
  simp only [shift, ← cap_eq, e, km_eq_kernelTranslate, kernelTranslate, sum_vecMul, smul_vecMul, vecMul_vecMul]

section
variable (h : k ∈ smooth X 𝒱 Λ v)
include h
theorem km_mem_smooth (t y) : km X 𝒱 t (atP X v y) k ∈ smooth X 𝒱 Λ v := fun s => by
  refine ⟨?_, fun w n g => by rw [km_comm_of_commute (g := atP X w g) fun _ => mul_atP_comm_of_cpt_eq_one (cpt_jF_of_ne (X.pl.injective.ne n.symm) _) y, (h s).2 w n, LinearMap.map_smul]⟩
  obtain rfl | n := eq_or_ne s t
  · filter_upwards [(conj_lim (cond s y⁻¹ y)).eventually (h s).1] with g e
    conv_rhs => rw [← e]
    rw [km_atP_km_atP, km_atP_km_atP]; exact congrArg (fun g => km X 𝒱 s (atP X v g) k) (by cases s <;> simp [mul_assoc])
  · exact (h s).1.mono fun g e => by rw [km_comm_of_commute (absurd · n), e]

theorem level (s) : ∀ᶠ c in atTop, Inv s c fun g => km X 𝒱 s (atP X v g) k :=
  (hasBasis_cong.eventually_subset (h s).1).mono fun _ l y m => funext fun g => (km_atP_km_atP g y).symm.trans (congrArg _ (l m))

theorem map_kernelMean {M : Type} [AddCommGroup M] [Module ℂ_[p] M] (l : Kern K 𝒦 𝒱 →ₗ[ℂ_[p]] M) : l (mn X Λ k v s) = (Λ v).mean fun g => l (km X 𝒱 s (atP X v g) k) := by
  obtain ⟨c, i⟩ := (level h s).exists
  obtain ⟨T, _, w, j, -, e⟩ := NewVectorScalars.exists_mean (Λ v) c
  rw [mn, e i, e (s := s) (f := fun g => l (km X 𝒱 s (atP X v g) k)) fun y m => congrArg (l ∘ ·) (i y m), map_sum]; simp only [l.map_smul]

theorem kernelMean_mem_zetaKernels_inf_smooth (z : IsZeta X ϰ S k) (s) : mn X Λ k v s ∈ zetaKernels S X 𝒱 ϰ ⊓ smooth X 𝒱 Λ v := by
  obtain ⟨c, i⟩ := (level h s).exists
  obtain ⟨T, _, w, j, -, e⟩ := NewVectorScalars.exists_mean (Λ v) c
  rw [mn, e i]; exact sum_mem fun _ _ => Submodule.smul_mem _ _ ⟨isZeta_km z _ _, km_mem_smooth h _ _⟩

theorem km_mean_comm {t} (n : t ≠ s) (g) : km X 𝒱 t g (mn X Λ k v s) = mn X Λ (km X 𝒱 t g k) v s :=
  (map_kernelMean h _).trans (congrArg _ (funext fun _ => km_comm_of_commute (absurd · n)))
end

variable (X 𝒱 Λ v s) in
theorem exists_linear_eq_kernelMean : ∃ l : Module.End ℂ_[p] (Kern K 𝒦 𝒱), ∀ k ∈ smooth X 𝒱 Λ v, l k = mn X Λ k v s := by
  choose T _ w j _ e using NewVectorScalars.exists_mean (Λ v)
  exact (NewVectorScalars.exists_limit fun c => ∑ i, w c i • km X 𝒱 s (atP X v (j c i))).imp fun l z k h => z _ _ ((level h s).mono fun c i => by rw [mn, e c i]; simp)

theorem ev_ker (Λ : Line (𝒦 v) N) : ∀ᶠ g in 𝓝 1, ∃ j, Λ.ϰ j = 1 ∧ j.1 = g := (NewVectorScalars.small Λ).exists.elim fun c h => mem_of_superset (hasBasis_cong.mem c) h

variable (fit : Fits X 𝒱 hU ϰ S Λ) (hf : IsFund f) (h : k ∈ smooth X 𝒱 Λ v) (z : IsZeta X ϰ S k)
include fit h z

theorem km_kernelMean_eq_smul (u : U) : km X 𝒱 s u (mn X Λ k v s) = (ϰ u).1 • mn X Λ k v s := eigen fit (kernelMean_mem_zetaKernels_inf_smooth h z s).1 u fun w g _ => by
  obtain rfl | n := eq_or_ne w v
  · rw [map_kernelMean h, mn, ← NewVectorScalars.mean_onSide _ (level h s).exists.choose_spec (!s)]; simp only [km_atP_km_atP]; cases s <;> rfl
  · exact ((kernelMean_mem_zetaKernels_inf_smooth h z s).2 s).2 w n g

theorem exists_level (s) {Q : GL (Fin N) (𝒦 v) → Prop} (q : ∀ᶠ g in 𝓝 1, Q g) : ∃ (H : Subgroup _) (U' : _) (hU' : IsNeat U') (ϰ' : U' →* ℂ_[p]ˣ),
    IsOpenCompact₂ H ∧ (∀ g ∈ H, Q g ∧ km X 𝒱 s (atP X v g) k = k ∧ ∃ j, (Λ v).ϰ j = 1 ∧ j.1 = g) ∧ (∀ u : U', km X 𝒱 s u k = (ϰ' u).1 • k) ∧ (X.level 𝒱 hU' ϰ').IsStd p S ϰ' ∧
    (∀ a, a ∈ U' ↔ a ∈ U ∧ cp X v a ∈ H) ∧ ∀ u' : U', ∃ u : U, u.1 = u' ∧ ϰ u = ϰ' u' ∧ cp X v u.1 ∈ H := by
  obtain ⟨c, l⟩ := hasBasis_cong.mem_iff.1 (q.and ((h s).1.and (ev_ker (Λ v))))
  obtain ⟨H, e, cpt⟩ := exists_subgroup_cong (K := 𝒦 v) (N := N) c
  rw [← e] at l cpt
  obtain ⟨U', hU', ϰ', d⟩ := exists_deep fit H
  refine ⟨H, U', hU', ϰ', ⟨H.2, cpt⟩, l, fun u' => ?_, d⟩
  obtain ⟨u, a, b, m⟩ := d.2.2 u'
  rw [← a, ← b]
  refine eigen fit z u fun w g eg => ?_
  obtain rfl | n := eq_or_ne w v
  · obtain ⟨-, a, j, b, c⟩ := l (show g.1 ∈ H from eg ▸ m)
    rw [a, ← Subtype.ext c, b, Units.val_one, one_smul]
  · exact (h s).2 w n g

variable {π : Z.Form} {ω : GL (Fin N) (𝒦 v) → ℂ_[p]} (sph : HasSph X 𝒱 π (Λ v) ω) (hη : ClassOf X hU ϰ π η)
include hf sph hη

theorem target {x} (hx : Rel true ω x) (e : ∀ u : U, km X 𝒱 false u k = (ϰ u).1 • k) :
    (comb x fun g => capBilinearMap (f U) η (mn X Λ (km X 𝒱 true (atP X v g) k) v true)) ∈ exacts (X.level 𝒱 hU ϰ) := by
  obtain ⟨-, U', hU', ϰ', -, -, e', std, -⟩ := exists_level fit h z true (eventually_true _)
  have := sph U' U hU' hU ϰ' ϰ std.smooth fit.std.smooth (capBilinearMap (f U) η k)
    (class_cap (isKer (hU := hU') (hU' := hU) z e' e) z.closed hf fit.finite std fit.std (by simpa only [orb_sum] using z.sph) hη) true x hx
  obtain ⟨l, hl⟩ := exists_linear_eq_kernelMean X 𝒱 Λ v true
  have m : (comb x fun g => km X 𝒱 true (atP X v g) k) ∈ zetaKernels S X 𝒱 ϰ ⊓ smooth X 𝒱 Λ v :=
    sum_mem fun _ _ => Submodule.smul_mem _ _ ⟨isZeta_km z _ _, km_mem_smooth h _ _⟩
  have lin {M : Type} [AddCommGroup M] [Module ℂ_[p] M] (l : Kern K 𝒦 𝒱 →ₗ[ℂ_[p]] M) (F : _ → _) : (comb x fun g => l (F g)) = l (comb x F) := by
    simp only [comb, Finsupp.sum, map_sum l, l.map_smul]
  simp only [cond_true, shift_cap, lin, ← map_kernelMean m.2] at this
  simp only [← hl _ (km_mem_smooth h _ _), lin, hl _ m.2]
  refine this ((isKer (hU' := hU) (ϰ' := ϰ) (kernelMean_mem_zetaKernels_inf_smooth m.2 m.1 _).1 (km_kernelMean_eq_smul fit m.2 m.1) fun u => ?_).isCo_cap _ _)
  rw [km_mean_comm m.2 (by decide), ← hl _ m.2, ← l.map_smul, hl _ (Submodule.smul_mem _ _ m.2), ← lin]
  simp only [km_comm_of_commute (s := false) (t := true) nofun, e, LinearMap.map_smul, comb, Finsupp.smul_sum, smul_comm (ϰ u).1]

theorem source {x} (hx : Rel false ω x) (e : ∀ u : U, km X 𝒱 true u k = (ϰ u).1 • k) :
    (comb x fun g => capBilinearMap (f U) η (mn X Λ (km X 𝒱 false (atP X v g) k) v false)) ∈ exacts (X.level 𝒱 hU ϰ) := by
  obtain ⟨H, U', hU', ϰ', co, sm, e', std, mem, up⟩ := exists_level fit h z false
    (x.support.eventually_all.2 fun g _ => (conj_lim g⁻¹).eventually (ev_ker (Λ v)))
  have hk := isKer (hU := hU) (hU' := hU') z e e'
  choose l hl nl using fit.neb v
  have right (u : U) s a : η s (a * u) = η s a ᵥ* ((ϰ u).1 • X.rep 𝒱 u) := hη.mem.right u s a
  have conj g (m : g ∈ x.support) (u' : U') : ∃ u : U, u.1 = (atP X v g)⁻¹ * u' * atP X v g ∧
      X.rep 𝒱 (atP X v g)⁻¹ * (ϰ' u').1 • X.rep 𝒱 u' = (ϰ u).1 • X.rep 𝒱 u * X.rep 𝒱 (atP X v g)⁻¹ := by
    obtain ⟨u, a, b, c⟩ := up u'
    obtain ⟨w, d, e⟩ := exists_conj fit u g⁻¹ (sm _ c).2.2 ((sm _ c).1 g m)
    rw [MonoidHom.map_inv, inv_inv, a] at d
    exact ⟨w, d, by simp only [Matrix.mul_smul, Matrix.smul_mul, ← MonoidHom.map_mul, d, e, b, mul_inv_cancel_right]⟩
  have fix : ((Λ v).mean fun g => shift X (atP X v g) η) = η := .trans (congrArg (avg p) (funext₃ fun j s a => by
    simp only [Pi.smul_apply, shift, ← hl, right, vecMul_vecMul, Matrix.smul_mul, ← MonoidHom.map_mul]; simp [vecMul_smul, nl])) (avg_const (H := (Λ v).J) η)
  have ex := sph U U' hU hU' ϰ ϰ' fit.std.smooth std.smooth η hη false x hx
  simp only [cond_false, fix] at ex
  replace ex := exact_cap hk z.closed hf <| ex <| (Slant.co _).sum_mem fun g m => Submodule.smul_mem _ _
    ⟨funext fun _ => by simp [shift, hη.mem.nil], fun _ _ _ => by simp only [shift, mul_assoc, hη.mem.left], fun (u' : U') s a => by
      obtain ⟨u, d, e⟩ := conj g m u'
      show η s (a * u' * _) ᵥ* _ = η s _ ᵥ* _ ᵥ* ((ϰ' u').1 • X.rep 𝒱 u')
      rw [vecMul_vecMul, e, ← vecMul_vecMul, ← right, d]; simp only [mul_assoc, mul_inv_cancel_left]⟩
  have cJ : IsOpenCompact₂ (Λ v).J := ⟨(Λ v).isOpen, isCompact_iff_compactSpace.2 (Λ v).compactSpace⟩
  have n0 : (H.relIndex (Λ v).J : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (index_ne co.1 cJ.2)
  rw [← Submodule.smul_mem_iff _ n0, ← Submodule.sub_mem_iff_right _ ex]
  simp only [comb, Finsupp.sum, LinearMap.map_sum₂, LinearMap.map_smul₂, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun g m => ?_
  rw [smul_comm _ (x g), ← smul_sub, ← LinearMap.map_smul]
  have ker {a} (h : a ∈ cj g H) : ∃ j, (Λ v).ϰ j = 1 ∧ j.1 = a := by simpa only [mul_assoc, inv_inv, inv_mul_cancel_left, inv_mul_cancel, mul_one] using (sm _ (mem_conjugate_iff₂.1 h)).1 g m
  have ix := relIndex_conjugate_eq co cJ (g := g) (fun a h => (sm a h).2.2.elim fun j e => e.2 ▸ j.2) fun a h => (ker h).elim fun j e => e.2 ▸ j.2
  have : ((cj g H).subgroupOf (Λ v).J).FiniteIndex := ⟨ix.trans_ne (index_ne co.1 cJ.2)⟩
  have := Fintype.ofFinite (_ ⧸ (cj g H).subgroupOf (Λ v).J)
  refine Submodule.smul_mem _ _ ((congrArg (capBilinearMap (f U') (shift X (atP X v g) η) k - capBilinearMap (f U) η · ∈ exacts (X.level 𝒱 hU ϰ)) ?_).mp
    (cap_shift hk z.closed hf _ _ (conj g m) (fun q : _ ⧸ (cj g H).subgroupOf (Λ v).J => l q.out) (fun u : U => ?_) hη.mem hη.closed))
  · have per : (cj g H).subgroupOf (Λ v).J ≤ periods fun j => ((Λ v).ϰ j).1 • km X 𝒱 false (atP X v (g * j.1⁻¹)) k := fun a h j => by
      obtain ⟨b, b1, e⟩ := ker h
      dsimp only
      conv_rhs => rw [← (sm (g * a * g⁻¹)⁻¹ (H.inv_mem h)).2.1, km_atP_km_atP]
      rw [(Λ v).ϰ.map_mul, show (Λ v).ϰ a = 1 from (Subtype.ext e : b = a) ▸ b1, mul_one]; simp [mul_assoc]
    have := (avg_inv (p := p) (Subgroup.finiteIndex_of_le per)).trans (avg_eq per)
    simp only [(Λ v).ϰ.map_inv, Units.val_inv_eq_inv_val, Subgroup.coe_inv, inv_inv] at this
    simp only [mn, Line.mean, km_atP_km_atP, onSide, this]
    rw [← Subgroup.relIndex, ix, smul_inv_smul₀ n0]
    refine Finset.sum_congr rfl fun q _ => funext₃ fun t a a' => ?_
    show (ϰ (l q.out)).1 • X.rep 𝒱 (l q.out) * _ * k t a (a' * ((l q.out).1 * _)) = _
    simp [km_eq_kernelTranslate, kernelTranslate, hl, nl]
  · have key (a : U) : atP X v g * a * (atP X v g)⁻¹ ∈ U' ↔ cp X v a.1 ∈ cj g H := by
      simp only [mem, MonoidHom.map_mul, MonoidHom.map_inv, cp_atP_eq_self]
      exact and_iff_right_of_imp fun h => (exists_conj fit a g (ker h) (sm _ h).2.2).elim fun u e => e.1 ▸ u.2
    refine (existsUnique_congr fun q : _ ⧸ (cj g H).subgroupOf (Λ v).J => (key ((l q.out)⁻¹ * u)).trans ?_).2 (existsUnique_eq (a' := (QuotientGroup.mk ⟨_, cp_mem_J fit u⟩ : _ ⧸ (cj g H).subgroupOf (Λ v).J)))
    conv_rhs => rw [← QuotientGroup.out_eq' q, QuotientGroup.eq]
    simp [hl, Subgroup.mem_subgroupOf]

end ArtinSoluble.L.Multivectors.HeckeKernels
