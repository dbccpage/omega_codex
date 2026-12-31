import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.PowerSeries.SubalgebraCoefficients
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RootProjectorStatements

noncomputable section
namespace ProPGrothendieck.SO.A.U
open PowerSeries Finset ProPGrothendieck.SO.P Filter Topology Matrix
open scoped Classical
set_option maxHeartbeats 600000 in
theorem transcendental_subalgebra_derivative {p : ℕ} [Fact p.Prime] {Y : Type} {t : Y → Y} {s α β : ℂ_[p]} {σ} (h : IsVariableShift s σ) {r : ℕ} {μ B} (l : (Fin r → PolynomialPowerSeries ℂ_[p]⟦X⟧) →ₗ[PolynomialPowerSeries ℂ_[p]⟦X⟧] Y → PolynomialPowerSeries ℂ_[p]⟦X⟧) (li : Function.Injective l) {Z} (hZ : LinearMap.range l = Z) (zc : IsAdicallyClosed (Z : Set (Y → PolynomialPowerSeries ℂ_[p]⟦X⟧)))
    (zs : ∀ c, (X : PolynomialPowerSeries ℂ_[p]⟦X⟧) • c ∈ Z → c ∈ Z) (zT : ∀ c ∈ Z, σ ∘ c ∘ t ∈ Z) (lt : ∀ x, IsLogarithmLimitOn t (l x) (aw ∘ l x - l (de α β μ B 0 x))) {A : Subalgebra ℂ_[p] ℂ_[p]⟦X⟧} (tr : Transcendental A (X : ℂ_[p]⟦X⟧)) (dA : ∀ f ∈ A, derivative (R := _) f ∈ A)
    (aA : ∀ f, IsAlgebraic A f → f ∈ A) {G : Polynomial A} (gm : G.Monic) (gs : G.Separable) {N : ℕ} (kl : ∀ c ∈ Z, ∀ y, X ∣ Polynomial.aeval (tu t) ((G ^ N).map (cc.comp A.val.toRingHom)) c y) {m : ℕ}
    (rk : ∀ c : Fin m → Y → _, (∀ i, c i ∈ Z ∧ c i ∈ Bd Y A) → ∃ f : Fin m → PolynomialPowerSeries A, f ≠ 0 ∧ ∑ i, mp A.val.toRingHom (f i) • c i = 0) (F : ℕ → Submodule (PolynomialPowerSeries ℂ_[p]⟦X⟧) (Y → PolynomialPowerSeries ℂ_[p]⟦X⟧)) (hF : ∀ n, IsAdicallyClosed (F n : Set (Y → PolynomialPowerSeries ℂ_[p]⟦X⟧)) ∧ (∀ c ∈ F n, σ ∘ c ∘ t ∈ F n) ∧
      (n ≠ 1 → ∀ x, l x ∈ F n → l (de α β μ B 0 x) ∈ F n ∧ ∃ f : PolynomialPowerSeries ℂ_[p]⟦X⟧, constantCoeff f ≠ 0 ∧ f • l x ∈ Submodule.span (PolynomialPowerSeries ℂ_[p]⟦X⟧) {c | c ∈ Z ∧ c ∈ F n ∧ c ∈ Bd Y A})) :
    ∃ (J : Finset ℂ_[p]⟦X⟧) (ε : J → _), IsRootProjectorFamily α β μ B (fun n => (F n).comap l) Subtype.val ε := by
  obtain ⟨iv, J, ρ, η, W₀, η1, η0, ηs, η3, w1, w2, b2⟩ := exists_stable_submodules_topologically_nilpotent h l li hZ zc zs zT aA gm gs kl
  have zl (x) : l x ∈ Z := hZ.le ⟨x, rfl⟩
  clear kl zc zT gm gs
  choose L ι i1 i2 using fun j => X_pow_dvd_sub_log_series (t := t) (ρ j).1
  let δ (f : ℂ_[p]⟦X⟧) := de α β μ (B - cc f • 1) 0
  have δ1 (f x) : δ f x = de α β μ B 0 x - cc f • x := by simp [δ, de, sub_mulVec, smul_mulVec, add_sub_right_comm]
  have b3 {j x} (a : l x ∈ W₀ j) (n) : ∃ K, ∀ y, X ^ n ∣ l (δ (L j) x) y - (aw ∘ l x - (∑ i ∈ range K, cc (C ((-1) ^ i / (i + 1) : ℂ_[p]) * ι j ^ (i + 1)) • (nn t (ρ j).1) ^ (i + 1)) (l x)) y :=
    (i2 j _ _ (lt x) (b2 a) n).imp fun K o y => by convert (o y).neg_right using 1; simp only [δ1, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have b4 {j x} (a : l x ∈ W₀ j) (W : AddSubgroup _) (c : IsAdicallyClosed (W : Set (Y → PolynomialPowerSeries ℂ_[p]⟦X⟧))) (w : ∀ c ∈ W, c ∘ t ∈ W ∧ aw ∘ c ∈ W ∧ ∀ a : A, cc a.1 • c ∈ W) (o : l x ∈ W) : l (δ (L j) x) ∈ W := c _ fun n => (b3 a n).elim fun K q => ⟨_, sub_mem (w _ o).2.1 (by
    rw [LinearMap.sum_apply]
    exact sum_mem fun i _ => (w _ ((show ∀ i : ℕ, (nn t (ρ j).1 ^ i) (l x) ∈ W from fun i => i.rec o fun i I => by rw [pow_succ']; exact sub_mem (w _ I).1 ((w _ I).2.2 (ρ j))) (i + 1))).2.2 ⟨_, mul_mem (A.algebraMap_mem _) (pow_mem ((i1 j).elim (· ▸ zero_mem _) (iv _)) _)⟩), q⟩
  have b5 {j x} (a : l x ∈ W₀ j) : l (δ (L j) x) ∈ W₀ j := b4 a _ (w1 j) (fun c o => ⟨(w2 j c o).1, (w2 j c o).2.1, fun _ => (w2 j c o).2.2 _⟩) a
  have δs (f) (S : Finset J) (x : J → _) : δ f (∑ j ∈ S, x j) = ∑ j ∈ S, δ f (x j) := funext fun a => by simp [δ, de, mulVec_sum, ← aw_eq_X_mul_dw, sum_add_distrib]
  have ηd (j f x) : η j (δ f x) = δ f (η j x) := by
    conv_lhs => rw [← ηs x, δs, map_sum]
    rw [sum_congr rfl fun i _ => η0 (i := i) (by convert add_mem (b5 (η1 i x)) ((w2 i _ (η1 i x)).2.2 (cc (L i) - cc f)) using 1; simp [δ1, sub_smul])]; simp
  have nl {j} (K : ℕ) : ∀ x, l x ∈ W₀ j → (∀ y, X ∣ ((nn t (ρ j).1) ^ K) (l x) y) → ∀ a, X ∣ ((B - cc (L j) • 1) ^ K *ᵥ x) a := K.rec (fun x _ o a => by
      choose c e using o
      obtain ⟨x', rfl⟩ := hZ.ge (zs c ((funext e : l x = (X : PolynomialPowerSeries ℂ_[p]⟦X⟧) • c) ▸ zl x))
      exact ⟨x' a, by simpa using congrFun (li ((funext e : l x = _).trans (map_smul l X x').symm)) a⟩) fun K I x a o b => by
    obtain ⟨M, q⟩ := b3 a 1
    have := (I _ (b5 a) (fun y => ?_) b).sub (dvd_linearMap_apply ((B - cc (L j) • 1) ^ K).mulVecLin (c := fun a => X * dw (x a)) (fun _ => dvd_mul_right ..) b)
    · simpa [δ, de, mulVec_add, pow_succ] using this
    generalize nn t (ρ j).1 = n at *
    have := ((dvd_linearMap_apply (n ^ K) (fun y => (pow_one X).symm.dvd.trans (q y)) y).add (dvd_linearMap_apply (n ^ K) (c := aw ∘ l x) (fun _ => dvd_mul_right ..) y)).sub (dvd_sum fun i (_ : i ∈ range M) => (dvd_linearMap_apply (n ^ i) o y).mul_left (cc (C ((-1) ^ i / (i + 1) : ℂ_[p]) * ι j ^ (i + 1))))
    rw [← Pi.sub_def, map_sub, map_sub, LinearMap.sum_apply, map_sum] at this
    refine this.trans (Eq.dvd ?_)
    simp [-map_mul, ← Module.End.mul_apply, ← pow_add, add_left_comm K]; ring
  have bc : IsAdicallyClosed (Bd Y A : Set (Y → PolynomialPowerSeries ℂ_[p]⟦X⟧)) := fun c o y j n => let ⟨z, a, b⟩ := o (j + 1); sub_eq_zero.1 ((map_sub ..).symm.trans (X_pow_dvd_iff.1 (b y) j j.lt_succ_self)) ▸ a y j n
  have bw : ∀ c ∈ Bd Y A, aw ∘ c ∈ Bd Y A := fun c o y j n => by cases j; exacts [by simp [aw_eq_X_mul_dw], by simpa [aw_eq_X_mul_dw, coeff_succ_X_mul, coeff_coeff_dw] using dA _ (o y _ n)]
  have bm (f : PolynomialPowerSeries A) : ∀ c ∈ Bd Y A, mp A.val.toRingHom f • c ∈ Bd Y A := fun c o y j n => by
    simp only [Pi.smul_apply, smul_eq_mul, coeff_mul, Polynomial.finsetSum_coeff, Polynomial.coeff_mul]
    exact sum_mem fun _ _ => sum_mem fun _ _ => mul_mem (by simp [mp]) (o ..)
  have ba (a : A) (c) (o : c ∈ Bd Y A) : cc a.1 • c ∈ Bd Y A := by simpa [mp] using bm (C (.C a)) c o
  have ηb (j x) : l x ∈ Bd Y A → l (η j x) ∈ Bd Y A := η3 j x (Bd Y A).toAddSubgroup bc fun c o => ⟨shift_comp_mem_of_isAdicallyClosed h bc bw (x := c ∘ t) fun y => o _, fun a => ba a c o⟩
  have ηF (n j x) : l x ∈ F n → l (η j x) ∈ F n := η3 j x (F n).toAddSubgroup (hF n).1 fun c o => ⟨(hF n).2.1 c o, fun _ => (F n).smul_mem _ o⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℂ_[p]⟦X⟧ → Matrix _ _ _, ∀ f x, ε f *ᵥ x = ∑ j with L j = f, η j x := ⟨fun f => LinearMap.toMatrix' (∑ j with L j = f, η j), fun f x => by rw [LinearMap.toMatrix'_mulVec, LinearMap.sum_apply]⟩
  have ε2 (f g x) : ε f *ᵥ ε g *ᵥ x = if f = g then ε g *ᵥ x else 0 := by
    simp only [hε, map_sum, fun i j => η0 (j := j) (η1 i x), sum_ite_eq', mem_filter, mem_univ, true_and]
    split_ifs with o
    exacts [o ▸ sum_congr rfl fun j u => if_pos (mem_filter.1 u).2, sum_eq_zero fun j u => if_neg fun w => o ((mem_filter.1 u).2.symm.trans w)]
  have εd (f g x) : ε f *ᵥ δ g x = δ g (ε f *ᵥ x) := by simp only [hε, δs, ηd]
  refine ⟨univ.image L, fun f => ε f, mulVec_injective (funext fun x => by rw [sum_mulVec, sum_coe_sort _ (ε · *ᵥ x), one_mulVec]; simp only [hε, sum_fiberwise_of_maps_to fun j => mem_image_of_mem L, ηs]), ?_⟩
  rintro ⟨f, -⟩ _ rfl
  refine ⟨fun i o => mulVec_injective (funext fun x => by simpa [Subtype.ext_iff.not.1 o] using ε2 i f x), mulVec_injective (funext fun x => by simpa [δ, de, mulVec_add, add_mulVec, ← aw_eq_X_mul_dw, aw_mulVec, ← add_assoc] using εd f 0 x), ?_, ?_⟩
  · obtain ⟨K, o⟩ := (eventually_all.2 fun j => eventually_all.2 fun b => b2 (η1 j (Pi.single b 1)) 1).exists
    refine ⟨K, Matrix.ext fun a b => ?_⟩
    rw [← Matrix.map_pow, ← Matrix.map_mul, map_apply, Matrix.zero_apply, ← X_dvd_iff, (show ∀ M : Matrix (Fin r) (Fin r) (PolynomialPowerSeries ℂ_[p]⟦X⟧), M a b = (M *ᵥ Pi.single b 1) a by simp) (_ * _), ← mulVec_mulVec, hε, mulVec_sum, Finset.sum_apply]
    exact dvd_sum fun j u => (congrArg (fun g => X ∣ ((B - cc g • 1) ^ K *ᵥ η j (Pi.single b 1)) a) (mem_filter.1 u).2).mp (nl K _ (η1 j _) (fun y => (pow_one X).symm.dvd.trans (o j b y)) a)
  rintro n _ rfl
  have fe (x) (o : l x ∈ F n) : l (ε f *ᵥ x) ∈ F n := by rw [hε, map_sum]; exact sum_mem fun j _ => ηF n j x o
  refine ⟨by rintro _ ⟨x, o, rfl⟩; exact fe x o, fun n1 _ _ => ⟨A, m, (((F n).comap l).map (ε f).mulVecLin).toAddSubgroup ⊓ (Bd Y A).toAddSubgroup.comap l.toAddMonoidHom, tr, ?_, fun x => (rk (l ∘ Subtype.val ∘ x) fun i => ⟨zl _, (x i).2.2⟩).imp fun g o =>
    ⟨o.1, li (by simpa using o.2)⟩, ?_⟩⟩
  · rintro _ ⟨⟨x, o, rfl⟩, b⟩
    refine ⟨⟨x, o, rfl⟩, ⟨⟨δ f x, show l (δ f x) ∈ F n by rw [δ1, map_sub, map_smul]; exact sub_mem ((hF n).2.2 n1 x o).1 ((F n).smul_mem _ o), εd f f x⟩, show l (δ f (ε f *ᵥ x)) ∈ Bd Y A from ?_⟩,
      fun g => ⟨Submodule.smul_mem _ _ ⟨x, o, rfl⟩, show l _ ∈ Bd Y A by rw [map_smul]; exact bm g _ b⟩⟩
    replace b : l (ε f *ᵥ x) ∈ Bd Y A := b
    rw [← (ε2 f f x).trans (if_pos rfl), hε f (ε f *ᵥ x), δs, map_sum]
    exact sum_mem fun j u => (congrArg (fun g => l (δ g (η j (ε f *ᵥ x))) ∈ Bd Y A) (mem_filter.1 u).2).mp (b4 (η1 j _) (Bd Y A).toAddSubgroup bc (fun c o => ⟨fun y => o _, bw c o, fun a => ba a c o⟩) (ηb j _ b))
  rintro _ ⟨x, o, rfl⟩
  obtain ⟨g, g0, w⟩ := ((hF n).2.2 n1 x o).2
  refine ⟨_, g0, g • ε f *ᵥ x, ?_, fun a => X_dvd_iff.2 (by simp)⟩
  rw [← map_smul, show {c | c ∈ Z ∧ c ∈ F n ∧ c ∈ Bd Y A} = l '' {y | l y ∈ F n ∧ l y ∈ Bd Y A} from Set.ext fun c => ⟨fun u => (hZ.ge u.1).elim fun y v => ⟨y, by rw [← v] at u; exact u.2, v⟩, by rintro ⟨y, u, rfl⟩; exact ⟨zl y, u⟩⟩,
    ← Submodule.map_span, ← Submodule.mem_comap, Submodule.comap_map_eq_of_injective li] at w
  rw [← mulVec_smul]
  refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span (ε f).mulVecLin w)
  rintro _ ⟨y, u, rfl⟩
  exact ⟨⟨y, u.1, rfl⟩, show l (ε f *ᵥ y) ∈ Bd Y A by rw [hε, map_sum]; exact sum_mem fun j _ => ηb j y u.2⟩
end ProPGrothendieck.SO.A.U
