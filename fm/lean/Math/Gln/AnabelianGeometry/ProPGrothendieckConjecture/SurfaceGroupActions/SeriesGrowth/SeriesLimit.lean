import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.BoundedFamilies

noncomputable section
namespace ProPGrothendieck.SeriesGrowthTranscendence
open PowerSeries Filter
section
variable {I C D : Type} [NormedField C] [NormedField D] {𝒰 : Ultrafilter I} {l : (I → C) → D}
def limRel (H : IsStandardPartMap 𝒰 l) (f : I → C⟦X⟧) (g : D⟦X⟧) : Prop :=
  ∃ s : (fnR C 𝒰)⟦X⟧, (∀ i, map (fnEv 𝒰 i) s = f i) ∧ map H.hom s = g
variable {H : IsStandardPartMap 𝒰 l} {f f' : I → C⟦X⟧} {g g' : D⟦X⟧}
theorem limRel_iff : limRel H f g ↔ ∀ k, Fn 𝒰 (fun i => coeff k (f i)) ∧ coeff k g = l fun i => coeff k (f i) := by
  constructor
  · rintro ⟨s, hs, rfl⟩ k
    have : (fun i => coeff k (f i)) = (coeff k s).1 := by
      funext i
      rw [← hs i, coeff_map, fnEv_apply]
    rw [this, coeff_map]
    exact ⟨(coeff k s).2, rfl⟩
  · intro h
    refine ⟨PowerSeries.mk fun k => ⟨_, (h k).1⟩, fun i => ?_, ?_⟩
    · ext k
      rw [coeff_map, coeff_mk, fnEv_apply]
    · ext k
      rw [coeff_map, coeff_mk]
      exact (h k).2.symm
theorem limRel_zero : limRel H (fun _ => 0) 0 := ⟨0, fun _ => map_zero _, map_zero _⟩
theorem limRel_one : limRel H (fun _ => 1) 1 := ⟨1, fun _ => map_one _, map_one _⟩
theorem limRel.add (h : limRel H f g) (h' : limRel H f' g') : limRel H (fun i => f i + f' i) (g + g') := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := h'
  exact ⟨s + t, fun i => by rw [map_add, hs, ht], map_add _ _ _⟩
theorem limRel.sub (h : limRel H f g) (h' : limRel H f' g') : limRel H (fun i => f i - f' i) (g - g') := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := h'
  exact ⟨s - t, fun i => by rw [map_sub, hs, ht], map_sub _ _ _⟩
theorem limRel.mul (h : limRel H f g) (h' : limRel H f' g') : limRel H (fun i => f i * f' i) (g * g') := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := h'
  exact ⟨s * t, fun i => by rw [map_mul, hs, ht], map_mul _ _ _⟩
theorem limRel.neg (h : limRel H f g) : limRel H (fun i => -f i) (-g) := by
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨-s, fun i => by rw [map_neg, hs], map_neg _ _⟩
theorem limRel.pow (h : limRel H f g) (n : ℕ) : limRel H (fun i => f i ^ n) (g ^ n) := by
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨s ^ n, fun i => by rw [map_pow, hs], map_pow _ _ _⟩
theorem limRel_sum {J : Type} (S : Finset J) {f : I → J → C⟦X⟧} {g : J → D⟦X⟧}
    (h : ∀ j ∈ S, limRel H (f · j) (g j)) : limRel H (fun i => ∑ j ∈ S, f i j) (∑ j ∈ S, g j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using limRel_zero
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem limRel_prod {J : Type} (S : Finset J) {f : I → J → C⟦X⟧} {g : J → D⟦X⟧}
    (h : ∀ j ∈ S, limRel H (f · j) (g j)) : limRel H (fun i => ∏ j ∈ S, f i j) (∏ j ∈ S, g j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using limRel_one
  | insert a S ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem limRel_symplectic {h : ℕ} {u v : I → Ix h → C⟦X⟧} {u' v' : Ix h → D⟦X⟧} (hu : ∀ j, limRel H (u · j) (u' j))
    (hv : ∀ j, limRel H (v · j) (v' j)) : limRel H (fun i => sy (u i) (v i)) (sy u' v') :=
  limRel_sum Finset.univ (f := fun i j => u i (.inl j) * v i (.inr j) - u i (.inr j) * v i (.inl j))
    fun _ _ => ((hu _).mul (hv _)).sub ((hu _).mul (hv _))
theorem limRel.eq (h : limRel H f g) (h' : limRel H f' g') (e : ∀ᶠ i in 𝒰, f i = f' i) : g = g' := by
  ext k
  rw [(limRel_iff.1 h k).2, (limRel_iff.1 h' k).2]
  exact H.congr (limRel_iff.1 h k).1 (e.mono fun i hi => by rw [hi])
theorem limRel.bd (h : limRel H f g) {r M : ℝ} (e : ∀ᶠ i in 𝒰, Bd r M (f i)) : Bd r M g := by
  intro k
  rw [(limRel_iff.1 h k).2]
  exact le_of_tendsto ((H.nrm _ (limRel_iff.1 h k).1).mul_const (r ^ k)) (e.mono fun i hi => hi k)
theorem limRel_C {a : I → C} (ha : Fn 𝒰 a) : limRel H (fun i => PowerSeries.C (a i)) (PowerSeries.C (l a)) :=
  ⟨PowerSeries.C ⟨a, ha⟩, fun _ => map_C _ _, map_C _ _⟩
theorem limRel_seriesFamilyLimit (h : ∀ k, Fn 𝒰 fun i => coeff k (f i)) : limRel H f (seriesFamilyLimit l f) :=
  limRel_iff.2 fun k => ⟨h k, coeff_mk _ _⟩
def limCst (C : Type) [NormedField C] (𝒰 : Ultrafilter I) : C →+* fnR C 𝒰 :=
  (Pi.constRingHom I C).codRestrict (fnR C 𝒰) fun x => fn_const 𝒰 x
theorem limRel_ex [CharZero C] [CharZero D] {a : I → C} (ha : Fn 𝒰 a) : limRel H (fun i => ex (a i)) (ex (l a)) := by
  refine ⟨rescale ⟨a, ha⟩ (map (limCst C 𝒰) (PowerSeries.exp C)), fun i => ?_, ?_⟩
  · ext k
    simp only [ex, coeff_map, coeff_rescale, map_mul, map_pow]
    rfl
  · ext k
    simp only [ex, coeff_map, coeff_rescale, map_mul, map_pow, coeff_exp]
    congr 1
    exact (RingHom.map_rat_algebraMap (H.hom.comp (limCst C 𝒰)) _)
theorem map_symplectic {R S : Type} [CommRing R] [CommRing S] {h : ℕ} (φ : R →+* S) (u v : Ix h → R) :
    φ (sy u v) = sy (fun j => φ (u j)) (fun j => φ (v j)) := by
  simp only [sy, map_sum, map_sub, map_mul]
theorem symplectic_limit_eq_zero (H : IsStandardPartMap 𝒰 l) {h : ℕ} {u v : I → Ix h → C} (hu : ∀ j, Fn 𝒰 (u · j)) (hv : ∀ j, Fn 𝒰 (v · j))
    (e : ∀ᶠ i in 𝒰, sy (u i) (v i) = 0) : sy (fun j => l (u · j)) (fun j => l (v · j)) = 0 := by
  have := (limRel_symplectic (H := H) (u := fun i j => PowerSeries.C (u i j)) (v := fun i j => PowerSeries.C (v i j))
    (fun j => limRel_C (hu j)) (fun j => limRel_C (hv j))).eq limRel_zero
    (e.mono fun i hi => by rw [← map_symplectic, hi, map_zero])
  rw [← map_symplectic] at this
  exact PowerSeries.C_injective (this.trans (map_zero _).symm)
end
theorem lim_to_finite {p : ℕ} (hp : p ≠ 0) (h m : ℕ) : (PrimePowerTorsionTuples p m : Set (Ix h → Ab)).Finite := by
  have h1 : {x : Ab | x ^ p ^ m = 1}.Finite :=
    (Polynomial.nthRoots (p ^ m) (1 : Ab)).finite_toSet.subset fun x hx =>
      (Polynomial.mem_nthRoots (pow_pos (Nat.pos_of_ne_zero hp) m)).2 hx
  exact Set.Finite.pi' fun _ => h1
theorem lim_to_mono {p h m : ℕ} {ζ : Ix h → Ab} (hz : ζ ∈ PrimePowerTorsionTuples p m) : ζ ∈ PrimePowerTorsionTuples p (m + 2) := fun i => by
  rw [pow_add, pow_mul, hz i, one_pow]
theorem lim_one_mem (p h m : ℕ) : (1 : Ix h → Ab) ∈ PrimePowerTorsionTuples p m := fun _ => one_pow _
section
variable {p h : ℕ} {I C D : Type} [NormedField C] [CharZero C] [Algebra Ab C] [NormedField D] [CharZero D] [Algebra Ab D]
  {𝒰 : Ultrafilter I} {l : (I → C) → D} {H : IsStandardPartMap 𝒰 l} {α : I → Ix h → C}
omit [CharZero C] [Algebra Ab C] in
theorem fn_apply_of_norm_le_one (hα : ∀ i, ‖α i‖ ≤ 1) (j : Ix h) : Fn 𝒰 (α · j) :=
  ⟨1, Eventually.of_forall fun i => (norm_le_pi_norm (α i) j).trans (hα i)⟩
theorem limRel_series_term_of_norm_le_one (hA : ∀ x, l (fun _ => algebraMap Ab C x) = algebraMap Ab D x) (hα : ∀ i, ‖α i‖ ≤ 1)
    (ζ : Ix h → Ab) (j : Ix h) : limRel H (fun i => dd (α i) ζ j) (dd (fun j => l (α · j)) ζ j) := by
  simp only [dd, smul_eq_C_mul]
  rw [← hA]
  exact ((limRel_C (fn_const 𝒰 _)).mul (limRel_ex (fn_apply_of_norm_le_one hα j))).sub limRel_one
theorem limRel_tr (hp : p ≠ 0) (hA : ∀ x, l (fun _ => algebraMap Ab C x) = algebraMap Ab D x) (hα : ∀ i, ‖α i‖ ≤ 1)
    (n : ℕ) (a : Ix h → ℕ) {F : I → (Ix h → Ab) → C⟦X⟧} {G : (Ix h → Ab) → D⟦X⟧}
    (hF : ∀ ζ ∈ PrimePowerTorsionTuples p (n + 2), limRel H (F · ζ) (G ζ)) :
    limRel H (fun i => tr p (α i) n a (F i)) (tr p (fun j => l (α · j)) n a G) := by
  simp only [tr, finsum_mem_eq_finite_toFinset_sum _ (lim_to_finite hp h (n + 2))]
  exact limRel_sum _ fun ζ hz => (limRel_prod Finset.univ (f := fun i j => (dd (α i) ζ j + 1) ^ a j)
    fun j _ => ((limRel_series_term_of_norm_le_one hA hα ζ j).add limRel_one).pow _).mul (hF ζ ((Set.Finite.mem_toFinset _).1 hz))
theorem lim_fn_row [IsUltrametricDist C] (hG : GrowthClosure) (hp : p.Prime) (hn : ‖(p : C)‖ = (p : ℝ)⁻¹) (hα : ∀ i, ‖α i‖ ≤ 1)
    {y : I → Ix h → C} {Φ : I → (Ix h → Ab) → Submodule C (Ix h → C)} {θ c : ℝ}
    {F : I → Ix h → Ix h → (Ix h → Ab) → C⟦X⟧} (hR : ∀ᶠ i in 𝒰, Row p (α i) (y i) (Φ i) θ c (F i))
    {m : ℕ} {ζ : Ix h → Ab} (hz : ζ ∈ PrimePowerTorsionTuples p m) (j j' : Ix h) (k : ℕ) : Fn 𝒰 fun i => coeff k (F i j j' ζ) := by
  have hp0 : (0 : ℝ) < ((p : ℝ) ^ 2)⁻¹ ^ k := by
    have := hp.pos
    positivity
  refine ⟨c * p ^ (m * θ) / ((p : ℝ) ^ 2)⁻¹ ^ k, hR.mono fun i hi => ?_⟩
  have h1 := hi.gr j j' m
  have h0 : 0 ≤ c * (p : ℝ) ^ (m * θ) := by
    have := h1 0 1 0
    simp only [pow_zero, mul_one, pow_one, one_mul] at this
    exact (norm_nonneg _).trans this
  rw [le_div_iff₀ hp0]
  exact (((hG p h C hp hn) (α i) m (hα i)).2 _ _ _ h0 h1).1 ζ (lim_to_mono hz) k
theorem lim_row [IsUltrametricDist C] (H : IsStandardPartMap 𝒰 l) (hG : GrowthClosure) (hp : p.Prime) (hn : ‖(p : C)‖ = (p : ℝ)⁻¹)
    (hA : ∀ x, l (fun _ => algebraMap Ab C x) = algebraMap Ab D x) (hα : ∀ i, ‖α i‖ ≤ 1)
    {y : I → Ix h → C} (hy : ∀ j, Fn 𝒰 (y · j)) {Φ : I → (Ix h → Ab) → Submodule C (Ix h → C)} {θ c : ℝ}
    {F : I → Ix h → Ix h → (Ix h → Ab) → C⟦X⟧} (hR : ∀ᶠ i in 𝒰, Row p (α i) (y i) (Φ i) θ c (F i)) :
    Row p (fun j => l (α · j)) (fun j => l (y · j)) (fun ζ => ls 𝒰 l (Φ · ζ)) θ c
      fun j j' ζ => seriesFamilyLimit l fun i => F i j j' ζ := by
  have hB := fun m ζ (hz : ζ ∈ PrimePowerTorsionTuples p m) => lim_fn_row (𝒰 := 𝒰) hG hp hn hα hR hz
  have hF : ∀ m, ∀ ζ ∈ PrimePowerTorsionTuples p m, ∀ j j', limRel H (fun i => F i j j' ζ) (seriesFamilyLimit l fun i => F i j j' ζ) :=
    fun m ζ hz j j' => limRel_seriesFamilyLimit (hB m ζ hz j j')
  have hd := limRel_series_term_of_norm_le_one (H := H) hA hα
  have h1 := hF 0 1 (lim_one_mem p h 0)
  refine ⟨fun j j' n a k => ?_, fun m ζ hz j j' => ?_, fun m ζ hz j => ?_, fun m ζ hz j v hv => ?_,
    fun j j' j'' => ?_, fun j j' => ⟨?_, ?_⟩⟩
  · exact (limRel_tr (F := fun i => F i j j' ^ k) hp.ne_zero hA hα n a
      fun ζ hz => (hF _ ζ hz j j').pow k).bd (hR.mono fun i hi => hi.gr j j' n a k)
  · exact (hF m ζ hz j j').eq (hF m ζ hz j' j).neg (hR.mono fun i hi => hi.alt m ζ hz j j')
  · exact (limRel_symplectic (u := fun i j' => F i j j' ζ) (v := fun i => dd (α i) ζ) (hF m ζ hz j) (hd ζ)).eq limRel_zero
      (hR.mono fun i hi => hi.ker m ζ hz j)
  · induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨u, hu, hw⟩ := hw
      obtain rfl : w = fun j => l (u · j) := funext fun j => (hw j).2.symm
      simp only [seriesFamilyLimit, coeff_mk]
      exact symplectic_limit_eq_zero H (u := fun i j' => coeff 0 (F i j j' ζ)) (fun j' => hB m ζ hz j j' 0) (fun j' => (hw j').1)
        (hR.mono fun i hi => hi.tor m ζ hz j _ (hu i))
    | zero => simp [sy]
    | add x z _ _ hx hz' =>
      rw [← add_zero (0 : D)]
      nth_rewrite 1 [← hx]
      rw [← hz']
      simp only [sy, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    | smul a x _ hx =>
      rw [← mul_zero a, ← hx]
      simp only [sy, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  · exact ((((hd 1 j).mul (h1 j' j'')).add ((hd 1 j').mul (h1 j'' j))).add ((hd 1 j'').mul (h1 j j'))).eq limRel_zero
      (hR.mono fun i hi => hi.kos j j' j'')
  · rw [seriesFamilyLimit, coeff_mk, ← H.zero]
    exact H.congr (hB 0 1 (lim_one_mem p h 0) j j' 0) (hR.mono fun i hi => (hi.one j j').1)
  · rw [seriesFamilyLimit, coeff_mk, H.congr (hB 0 1 (lim_one_mem p h 0) j j' 1) (hR.mono fun i hi => (hi.one j j').2)]
    have := map_sub H.hom (⟨_, fn_apply_of_norm_le_one hα j⟩ * ⟨_, hy j'⟩) (⟨_, fn_apply_of_norm_le_one hα j'⟩ * ⟨_, hy j⟩)
    rw [map_mul, map_mul] at this
    exact this
end
theorem lim_of : GrowthClosure → LimitOfSubspaces → LimitSecondOrderBound → LimitsOfRows := by
  intro hG hD hB p h C _ _ _ _ hp hn I D _ _ _ 𝒰 l Φ α y H hA
  refine ⟨hD p h I C D 𝒰 l Φ H hA, fun hα => ⟨fun b hy hb => ?_, fun n c B hb => ?_⟩⟩
  · obtain ⟨F, hF⟩ := Filter.Eventually.choice hb
    exact ⟨_, lim_row H hG hp hn hA hα hy hF⟩
  · obtain ⟨z, hz⟩ := Filter.Eventually.choice hb
    obtain ⟨F, hF⟩ := Filter.Eventually.choice hz
    obtain ⟨B', hB'⟩ := hB h n I C D 𝒰 l α F B H hα
      (fun m j j' k => lim_fn_row hG hp hn hα (hF.mono fun i hi => hi.1 m) (lim_one_mem p h 0) j j' k)
      (hF.mono fun i hi => hi.2.2)
    exact ⟨B', fun m j => l (z · m j), _, fun m => lim_row H hG hp hn hA hα (y := fun i => z i m)
      (fun j => ⟨c, hF.mono fun i hi => hi.2.1 m j⟩) (hF.mono fun i hi => hi.1 m),
      fun m j => H.le (hF.mono fun i hi => hi.2.1 m j), hB'⟩
end ProPGrothendieck.SeriesGrowthTranscendence
