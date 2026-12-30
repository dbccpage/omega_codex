import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part01.Lemmas.Part27

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
open Module Function LinearMap Submodule Filter
open scoped Quaternion
variable {p : ℕ} [Fact p.Prime] {m n : ℚ_[p]} {k R C E W Z Z' A G Γ Γ' : Type} [Field k] [CommRing R] [Algebra k R] [Field C] [Algebra k C] [AddCommGroup E] [Module ℚ_[p] E] [AddCommGroup W] [Module ℚ_[p] W] [AddCommGroup Z] [Module ℚ_[p] Z]
  [AddCommGroup Z'] [Module ℚ_[p] Z'] [Fintype A] (φ : ℍ[ℚ_[p], m, 0, n] →ₐ[ℚ_[p]] End ℚ_[p] E) (lg : E →+ R) (q : ℍ[ℚ_[p], m, 0, n]) (𝓕 : Filter G) (t : G → End ℚ_[p] E)
def ro : (A → ℍ[ℚ_[p], m, 0, n]) →ₗ[ℚ_[p]] (A → E) →ₗ[ℚ_[p]] E := ∑ a, lcomp _ _ (proj a) ∘ₗ φ.toLinearMap ∘ₗ proj a
theorem ro_apply_eq_sum (r : A → _) (x) : ro φ r x = ∑ a, φ (r a) (x a) := by simp [ro]
variable (k) in
def P2 : Submodule k (E → R) := span k {⇑lg, lg ∘ φ q}
variable (k A) in
def PeriodsOfPower : Submodule k ((A → E) → R) := span k (Set.range fun x : A × Fin 2 => fun z => lg (φ (![1, q] x.2) (z x.1)))
variable (k) in
def Cov (g : G → End ℚ_[p] Z) (LG : Γ → Z →+ R) (L : Set (Z →ₗ[ℚ_[p]] E)) (Eg : Z → Prop) : Prop := ∃ (T : Type) (_ : Fintype T) (J : T → Z →ₗ[ℚ_[p]] E) (J' : T → E →ₗ[ℚ_[p]] Z), (∀ z, Eg z → z = ∑ s, J' s (J s z)) ∧
  ∀ s, J s ∈ L ∧ (∀ᶠ σ in 𝓕, J' s ∘ₗ t σ = g σ ∘ₗ J' s) ∧ (∀ γ, LG γ ∘ J' s ∈ P2 k φ lg q) ∧ ∀ j ∈ L, j ∘ₗ J' s ∈ φ.range
variable {φ lg q 𝓕 t}
theorem cov_pi {I : Type} [Fintype I] {Z Γ : I → Type} [∀ i, AddCommGroup (Z i)] [∀ i, Module ℚ_[p] (Z i)] {g : ∀ i, G → End ℚ_[p] (Z i)} {LG : ∀ i, Γ i → Z i →+ R} {L : ∀ i, Set (Z i →ₗ[ℚ_[p]] E)} {Eg : ∀ i, Z i → Prop}
    (h : ∀ i, Cov k φ lg q 𝓕 t (g i) (LG i) (L i) (Eg i)) :
    Cov k φ lg q 𝓕 t (fun σ => .pi fun i => g i σ ∘ₗ proj i) (fun γ : Σ i, Γ i => (LG _ γ.2).comp (Pi.evalAddMonoidHom Z γ.1)) {y | ∃ i, ∃ j ∈ L i, y = j ∘ₗ proj i} fun z => ∀ i, Eg i (z i) := by
  classical
  choose T _ J J' a b c d e using h
  refine ⟨Σ i, T i, inferInstance, fun s => J _ s.2 ∘ₗ proj s.1, fun s => single _ _ s.1 ∘ₗ J' _ s.2, fun z o => ?_, fun ⟨i, s⟩ => ⟨⟨i, _, b i s, rfl⟩, (c i s).mono fun σ o => LinearMap.ext fun x => funext fun i' => ?_, fun ⟨i', γ⟩ => ?_, ?_⟩⟩
  · rw [Fintype.sum_sigma, ← Finset.univ_sum_single z]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.univ_sum_single]; exact (congrArg (single ℚ_[p] Z i) (a i _ (o i))).trans (map_sum _ _ _)
  · obtain rfl | u := eq_or_ne i' i
    exacts [by simpa using LinearMap.congr_fun o x, by simp [u]]
  · obtain rfl | u := eq_or_ne i' i
    exacts [by convert d _ s γ using 1; ext; simp, by convert (P2 k φ lg q).zero_mem using 1; ext; simp [u]]
  rintro _ ⟨i', j, o, rfl⟩
  obtain rfl | u := eq_or_ne i' i
  exacts [by convert e _ s j o using 1; ext; simp, by convert zero_mem φ.range using 1; ext; simp [u]]
variable (p0 : ∀ x, lg ∘ φ x ∈ P2 k φ lg q) (tφ : ∀ᶠ σ in 𝓕, ∀ x, Commute (t σ) (φ x)) {j : W →ₗ[ℚ_[p]] A → E}
include p0
theorem comp_ro_mem_pd {w : E →+ R} (h : ⇑w ∈ P2 k φ lg q) (r : A → _) : w ∘ ro φ r ∈ PeriodsOfPower k A φ lg q := by
  have a (x) (a : A) : (fun z => lg (φ x (z a))) ∈ PeriodsOfPower k A φ lg q := (span_le (p := (PeriodsOfPower k A φ lg q).comap (funLeft k R fun z : A → E => z a))).2
    (Set.pair_subset (subset_span ⟨(a, 0), by ext; simp [funLeft_apply]⟩) (subset_span ⟨(a, 1), rfl⟩)) (p0 x)
  rw [show w ∘ ro φ r = ∑ a, fun z => w (φ (r a) (z a)) from funext fun z => by simp [ro_apply_eq_sum]]
  exact sum_mem fun b _ => (span_le (p := (PeriodsOfPower k A φ lg q).comap (funLeft k R fun z : A → E => φ (r b) (z b)))).2 (Set.pair_subset (a _ b) (by have := a (q * r b) b; rw [map_mul] at this; exact this)) h
theorem disjoint_periods_ker_funLeft {T : Type} [Fintype T] (x : T → A → _) (c : 2 * Fintype.card A ≤ Fintype.card T) (li : LinearIndependent k fun s => lg ∘ ro φ (x s) ∘ j) : Disjoint (PeriodsOfPower k A φ lg q) (ker (funLeft k R j)) := by
  have : FiniteDimensional k (PeriodsOfPower k A φ lg q) := .span_of_finite _ (Set.finite_range _)
  have a := finrank_range_add_finrank_ker ((funLeft k R j).domRestrict (PeriodsOfPower k A φ lg q))
  have b : finrank k (PeriodsOfPower k A φ lg q) ≤ _ := finrank_range_le_card _
  have d := (LinearIndependent.of_comp (v := fun s => (⟨_, ⟨_, comp_ro_mem_pd p0 (subset_span (.inl rfl)) (x s)⟩, rfl⟩ : range ((funLeft k R j).domRestrict (PeriodsOfPower k A φ lg q)))) (Submodule.subtype _) li).fintype_card_le_finrank
  simp only [Fintype.card_prod, Fintype.card_fin] at b
  exact disjoint_iff_comap_eq_bot.2 (finrank_eq_zero.1 (show finrank k (ker ((funLeft k R j).domRestrict (PeriodsOfPower k A φ lg q))) = 0 by omega))
include tφ
theorem cov_up {g : G → End ℚ_[p] Z} {LG : Γ → Z →+ R} {L Eg} (h : Cov k φ lg q 𝓕 t g LG L Eg) {ι : W →ₗ[ℚ_[p]] Z} (hr : ∀ y ∈ L, ∃ r, y ∘ₗ ι = ro φ r ∘ₗ j) : ∃ i : (A → E) →ₗ[ℚ_[p]] Z,
    (∀ z x, Eg z ∨ z = 0 → (∀ y ∈ L, ∀ r, y ∘ₗ ι = ro φ r ∘ₗ j → y z = ro φ r x) → i x = z) ∧ (∀ γ, LG γ ∘ i ∈ PeriodsOfPower k A φ lg q) ∧ (∀ᶠ σ in 𝓕, ∀ x, i (t σ ∘ x) = g σ (i x)) ∧ ∀ y ∈ span ℚ_[p] L, y ∘ₗ i ∈ range (ro φ) := by
  obtain ⟨T, _, J, J', a, b⟩ := h
  choose r e using fun s => hr _ (b s).1
  refine ⟨∑ s, J' s ∘ₗ ro φ (r s), fun z x o u => (LinearMap.sum_apply ..).trans ((Finset.sum_congr rfl fun s _ => congrArg (J' s) (u _ (b s).1 _ (e s)).symm).trans (o.elim (a z · |>.symm) (by rintro rfl; simp))), fun γ => ?_,
    (tφ.and (eventually_all.2 fun s => (b s).2.1)).mono fun σ o x => ?_, (span_le (p := (range (ro φ)).comap (lcomp _ _ _))).2 fun y o => ?_⟩
  · convert sum_mem (t := Finset.univ) fun s _ => comp_ro_mem_pd p0 (w := (LG γ).comp (J' s).toAddMonoidHom) ((b s).2.2.1 γ) (r s) using 1
    ext; simp
  · simp only [LinearMap.sum_apply, LinearMap.comp_apply, map_sum, ro_apply_eq_sum]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun c _ => (congrArg (J' s) (LinearMap.congr_fun (o.1 _).eq _).symm).trans (LinearMap.congr_fun (o.2 s) _)
  choose u v using fun s => (b s).2.2.2 y o
  exact ⟨∑ s, fun c => u s * r s c, by rw [map_sum]; ext1 x; simp [ro_apply_eq_sum, show ∀ s z, φ (u s) z = y (J' s z) from fun s => LinearMap.congr_fun (v s)]⟩
theorem comp_mem_map_lcomp_span (m0 : m ≠ 0) (n0 : n ≠ 0) (inf : ¬ FiniteDimensional ℚ_[p] E) (θ : R →ₐ[k] C) (c2 : ∀ e, (∀ᶠ σ in 𝓕, t σ e = e) → e = 0) {g : G → End ℚ_[p] Z} {LG : Γ → Z →+ R} {L Eg} (h : Cov k φ lg q 𝓕 t g LG L Eg)
    {g' : G → End ℚ_[p] Z'} {LG' : Γ' → Z' →+ R} {L' Eg'} (h' : Cov k φ lg q 𝓕 t g' LG' L' Eg') {ι : W →ₗ[ℚ_[p]] Z} {ι' : W →ₗ[ℚ_[p]] Z'} (hr : ∀ y ∈ L, ∃ r, y ∘ₗ ι = ro φ r ∘ₗ j) (hr' : ∀ y ∈ L', ∃ r, y ∘ₗ ι' = ro φ r ∘ₗ j)
    (ji : ∀ r, ro φ r ∘ₗ j = 0 → r = 0) (dj : Disjoint (PeriodsOfPower k A φ lg q) (ker (funLeft k R j))) (bd : ∀ w : Option A → W → R, (∀ s, w s ∈ (PeriodsOfPower k A φ lg q).map (funLeft k R j) ∧ ∀ v, θ (w s v) = 0) → ¬ LinearIndependent k w)
    (b : Z →ₗ[ℚ_[p]] A → E) (b1 : b ∘ₗ ι = j) (b2 : ∀ a, proj a ∘ₗ b ∈ span ℚ_[p] L) (eq : ∀ᶠ σ in 𝓕, (∀ y ∈ span ℚ_[p] L, y ∘ₗ g σ = t σ ∘ₗ y) ∧ ∀ v, g σ (ι v) ∈ range ι) (e : ∀ v, Eg (ι v) ∧ ∀ γ, θ (LG γ (ι v)) = 0)
    (e' : ∀ v, Eg' (ι' v) ∧ ∀ γ, θ (LG' γ (ι' v)) = 0) (T : Submodule ℚ_[p] Z) [FiniteDimensional ℚ_[p] T] (hT : ∀ z, (∀ γ, θ (LG γ z) = 0) → z ∈ T) (c : A → Γ) (li : LinearIndependent k fun a => LG (c a) ∘ ι)
    (pt : ∀ y : A → k, ∃ d ≠ (0 : C), ∃ x, Eg x ∧ (∀ᶠ σ in 𝓕, g σ x - x ∈ range ι) ∧ ∀ a, θ (LG (c a) x) = y a • d) (ii : Injective ι') (st : ∀ x, ∀ y ∈ L', φ x ∘ₗ y ∈ span ℚ_[p] L')
    (pr : ∀ z, (∀ γ, θ (LG' γ z) = 0) → (∀ᶠ σ in 𝓕, g' σ z - z ∈ range ι') → z ∈ range ι') (r) : ro φ r ∘ₗ j ∈ (span ℚ_[p] L').map (lcomp _ _ ι') := by
  classical
  obtain ⟨i, i1, i2, -, i4⟩ := cov_up p0 tφ h hr
  obtain ⟨κ, k1, k2, k3, -⟩ := cov_up p0 tφ h' hr'
  have ij (v) : i (j v) = ι v := i1 _ _ (.inl (e v).1) fun y _ r o => LinearMap.congr_fun o v
  have kj (v) : κ (j v) = ι' v := k1 _ _ (.inl (e' v).1) fun y _ r o => LinearMap.congr_fun o v
  have bj (v) : b (ι v) = j v := LinearMap.congr_fun b1 v
  have bi (x) : b (i x) = x := funext fun a => (i4 _ (b2 a)).elim fun r o => by
    have u : ro φ (Pi.single a 1) = proj a := LinearMap.ext fun x => by simp [ro_apply_eq_sum, Pi.single_apply, apply_ite φ, ite_apply, DFunLike.ite_apply]
    obtain rfl := sub_eq_zero.1 (ji (r - Pi.single a 1) (LinearMap.ext fun v => by simp [o, u, ij, bj]))
    exact LinearMap.congr_fun (o.symm.trans u) x
  have sp (w) (o : w ∈ PeriodsOfPower k A φ lg q) (u : ∀ v, θ (w (j v)) = 0) : w ∈ span k (Set.range fun a => LG (c a) ∘ i) := by
    have y (a) : funLeft k R j (LG (c a) ∘ i) = LG (c a) ∘ ι := funext fun v => congrArg _ (ij v)
    obtain ⟨z, v⟩ := (mem_span_range_iff_exists_fun k).1 (not_not.1 fun v => bd _ (fun s => s.casesOn ⟨⟨w, o, rfl⟩, u⟩ fun a => ⟨⟨_, i2 _, y a⟩, fun v => (e v).2 _⟩) (li.option v))
    exact sub_eq_zero.1 (disjoint_def.1 dj (∑ a, z a • LG (c a) ∘ i - w) (sub_mem (sum_mem fun a _ => smul_mem _ _ (i2 _)) o) (mem_ker.2 (by simp only [map_sub, map_sum, map_smul, y, v, sub_self]))) ▸ sum_mem fun a _ => smul_mem _ _ (subset_span ⟨a, rfl⟩)
  have eb : ∀ᶠ σ in 𝓕, ∀ z, b (g σ z) = t σ ∘ b z := eq.mono fun σ o z => funext fun a => LinearMap.congr_fun (o.1 _ (b2 a)) z
  have le : span k (Set.range fun a => LG (c a) ∘ i) ≤ span k (Set.range fun γ => LG' γ ∘ κ) := span_le.2 (by
    rintro _ ⟨a, rfl⟩
    by_contra u
    obtain ⟨y, y0, y1⟩ := exists_dual_map_eq_bot_of_notMem u inferInstance
    obtain ⟨d, d0, x, x1, x2, x3⟩ := pt fun a => y (LG (c a) ∘ i)
    have ib : i (b x) = x := i1 _ _ (.inl x1) fun f o r v => sub_eq_zero.1 (c2 _ ((x2.and (eq.and (eb.and tφ))).mono fun σ ⟨⟨w, s⟩, s1, s2, s3⟩ => by
      have : ro φ r (b (g σ x)) = t σ (ro φ r (b x)) := by rw [s2, ro_apply_eq_sum, ro_apply_eq_sum, map_sum]; exact Finset.sum_congr rfl fun _ _ => (LinearMap.congr_fun (s3 _).eq _).symm
      rw [map_sub, ← this, ← show f (g σ x) = t σ (f x) from LinearMap.congr_fun (s1.1 f (subset_span o)) x, sub_eq_sub_iff_sub_eq_sub, ← map_sub, ← map_sub, ← map_sub, ← s, bj]
      exact LinearMap.congr_fun v w))
    have yy : ∀ w ∈ span k (Set.range fun a => LG (c a) ∘ i), θ (w (b x)) = y w • d := fun w o => eqOn_span' (f := θ.toLinearMap ∘ₗ proj (b x)) (g := y.smulRight d) (by rintro _ ⟨a, rfl⟩; exact (congrArg (θ <| LG _ ·) ib).trans (x3 a)) o
    obtain ⟨v, s⟩ := pr (κ (b x)) (fun γ => (yy _ (sp _ (k2 γ) fun v => (congrArg (θ <| LG' γ ·) (kj v)).trans ((e' v).2 γ))).trans (by rw [show y _ = 0 from y1.le ⟨_, subset_span ⟨γ, rfl⟩, rfl⟩, zero_smul]))
      ((x2.and (eb.and k3)).mono fun σ ⟨⟨w, s⟩, s1, s2⟩ => ⟨w, by rw [← s2, ← s1, ← map_sub, ← map_sub, ← s, bj, kj]⟩)
    have z : b (x - ι v) = 0 := funext fun a => c2 _ ((x2.and (eq.and (eb.and k3))).mono fun σ ⟨u, s1, s2, s3⟩ => by
      obtain ⟨w, o⟩ : g σ (x - ι v) - (x - ι v) ∈ range ι := by rw [map_sub, sub_sub_sub_comm]; exact sub_mem u (sub_mem (s1.2 v) ⟨v, rfl⟩)
      obtain rfl : w = 0 := ii (by rw [← kj, ← bj, o, map_sub, map_sub, s2, s3]; simp [bj, kj, s])
      exact (congrFun (s2 _) a).symm.trans (by rw [sub_eq_zero.1 (o.symm.trans ι.map_zero)]))
    rw [map_sub, sub_eq_zero, bj] at z
    exact smul_ne_zero y0 d0 ((x3 a).symm.trans (by rw [← ib, z, ij, (e v).2])))
  refine (submodule_eq_top_of_annihilator_finiteDimensional m0 n0 φ inf (((span ℚ_[p] L').map (lcomp _ _ ι')).comap (lcomp _ _ j ∘ₗ ro φ)) (fun u r ⟨y, o, v⟩ => ⟨φ u ∘ₗ y, (span_le (p := (span _ L').comap (llcomp _ _ _ _ (φ u)))).2 (st u) o, LinearMap.ext fun w =>
    (congrArg (φ u) (LinearMap.congr_fun v w)).trans (by simp [ro_apply_eq_sum])⟩) (T.map b) fun x o => ⟨i x, hT _ fun γ => ?_, bi x⟩).ge trivial
  have z : κ x = 0 := k1 _ _ (.inr rfl) fun y u r v => (map_zero y).trans ((ro_apply_eq_sum ..).trans (o r ⟨y, subset_span u, v⟩)).symm
  exact (congrArg θ ((span_le (p := ker (proj x))).2 (by rintro _ ⟨γ, rfl⟩; exact (congrArg (LG' γ) z).trans (map_zero _)) (le (sp _ (i2 γ) fun v => (congrArg (θ <| LG γ ·) (ij v)).trans ((e v).2 γ))))).trans (map_zero θ)
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
