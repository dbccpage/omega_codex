import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part26
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part19
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.OrbifoldSurfaceGroup ProPGrothendieck.CurveTowers.T.B
open ProPGrothendieck.CurveTowers.A.P (Su k1_grp padicPairSubgroup cocycle_conj_eq_translate k1_m K1e exists_closed_subgroup_mem_iff_forall_dvd padicInt_isUnit_of_not_prime_dvd k1_2)
open scoped Classical
theorem two_mul_symplecticSum_add_sum_cusps_eq_zero {Q F : Type} [Group Q] [CommRing F] (u v : Q →* Multiplicative F) (e : Q → F) (h : ∀ x y, e (x * y) = e x + e y - 2 * (v x).toAdd * (u y).toAdd) {g n} (a b : Fin g → Q) (c : Fin n → Q) (o : CuspidalExtension.rel a b c = 1) (z : ∀ i, v (c i) = 1) :
    2 * ∑ i, ((u (a i)).toAdd * (v (b i)).toAdd - (u (b i)).toAdd * (v (a i)).toAdd) + ∑ i, e (c i) = 0 := by
  have e1 : e 1 = 0 := by simpa using h 1 1
  have k : ∀ L : List Q, (∀ x ∈ L, v x = 1) → e L.prod = (L.map e).sum := fun L => by
    induction L with
    | nil => simp [e1]
    | cons x L i => exact fun m => by simp [h, m x, i fun y o => m y (by simp [o])]
  rw [CuspidalExtension.rel, ← List.prod_append] at o
  rw [← e1, ← o, k _ (List.forall_mem_append.2 ⟨List.forall_mem_ofFn_iff.2 (by simp), List.forall_mem_ofFn_iff.2 z⟩), List.map_append, List.sum_append, List.map_ofFn, List.map_ofFn, List.sum_ofFn, List.sum_ofFn, Finset.mul_sum]
  refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)
  have := h (a i * b i * (a i)⁻¹ * (b i)⁻¹) (b i * a i)
  rw [show _ * (b i * a i) = a i * b i by group, h (a i), h (b i), show v (_ * (b i)⁻¹) = 1 by simp, toAdd_one] at this
  rw [Function.comp_apply]
  linear_combination this
theorem not_linearIndependent_of_isotropic {F : Type} [Field F] {g : ℕ} (x y : Option (Fin g) → Fin g → F) (h : ∀ i j, ∑ k, (x i k * y j k - y i k * x j k) = 0) : ¬ LinearIndependent F fun i => Sum.elim (x i) (y i) := fun l => by
  let A : Matrix _ _ F := .of fun i => Sum.elim (x i) (y i)
  have d := Matrix.isUnit_det_J (Fin g) F
  have := Matrix.rank_add_rank_le_card_of_mul_eq_zero (A := A * Matrix.J (Fin g) F) (B := A.transpose) (by
    ext i j
    simpa [A, Matrix.mul_apply, Matrix.J, Matrix.one_apply, Fintype.sum_sum_type, ← sub_eq_add_neg, mul_comm] using h j i)
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ d, Matrix.rank_transpose, LinearIndependent.rank_matrix (M := A) l] at this
  simp at this
  omega
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p}
theorem exists_cochain_dvd_coboundary_sub_two_mul_prod {r : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q) {τ s : Y.Q →* Multiplicative ℤ_[p]} (c : Continuous τ) (c' : Continuous s) (z : ∀ i : Fin r, τ (S.c i.succ (ofAdd 1)) = 1 ∧ s (S.c i.succ (ofAdd 1)) = 1) {t} (t1 : τ t = ofAdd 1) (t2 : (p : ℤ_[p]) ^ 1 ∣ (s t).toAdd) :
    ∃ e w, k1A τ s (Set.range fun i : Fin r => S.c i.succ (ofAdd 1)) t e w ∧ ∀ g h, (p : ℤ_[p]) ∣ e 0 (g * h) - (e 0 g + e 0 h - 2 * (s g).toAdd * (τ h).toAdd) := by
  let ρ : Y.Q → ℤ_[p] × ℤ_[p] := fun g => (toAdd (τ g), toAdd (s g))
  have cρ : Continuous ρ := (continuous_toAdd.comp c).prodMk (continuous_toAdd.comp c')
  obtain ⟨F, f, f1, -⟩ := k1_grp S (ρ := ρ) (fun g h => by simp [ρ]) cρ fun i => by simp [ρ, z]
  choose W w1 w2 using fun k => (f k).2.2 1
  have tn : ∀ k d (n : ℕ), ρ d ∈ padicPairSubgroup p k 1 → F k ((t ^ n)⁻¹ * d * t ^ n) 0 = F k d (0 + ((n : ℤ_[p]), 0)) := fun k d n o => by
    rw [cocycle_conj_eq_translate (f k).1 o, ← (f k).1.2.2.1 d (0 + ((n : ℤ_[p]), 0)) (0, n * (s t).toAdd) (k1_m.2 ⟨dvd_zero _, t2.mul_left _⟩)]
    simp [ρ, t1]
  have ad : ∀ {F H}, K1e S ρ F H → ∀ a b, ρ a ∈ H → F (a * b) 0 = F a 0 + F b 0 := fun f a b o => by rw [f.1, sub_eq_add_neg, f.2.2.1 _ _ _ (neg_mem o)]
  have kl : ∀ {F H}, K1e S ρ F H → ∀ d ∈ Subgroup.normalClosure (Set.range fun i : Fin r => S.c i.succ (ofAdd 1)), (τ d = 1 ∧ s d = 1) ∧ F d 0 = 0 := fun {F H} f d m => by
    obtain ⟨A, -, a⟩ := exists_closed_subgroup_mem_iff_forall_dvd (n := 0) (ρ := ρ) (F := F) (fun g h x => by rw [f.1, sub_self]) f.2.1
    have : ((τ.ker ⊓ s.ker) ⊓ A).Normal := ⟨fun d m g => ⟨(inferInstance : (τ.ker ⊓ s.ker).Normal).conj_mem d m.1 g, (a _).2 fun x => by
      have := cocycle_conj_eq_translate f (d := d) (by simp only [ρ, show τ d = 1 from m.1.1, show s d = 1 from m.1.2]; exact H.zero_mem) g⁻¹ x
      rw [inv_inv] at this
      exact this ▸ (a d).1 m.2 _⟩⟩
    have := Subgroup.normalClosure_le_normal (N := (τ.ker ⊓ s.ker) ⊓ A) (Set.range_subset_iff.2 fun i => ⟨z i, (a _).2 fun x => by rw [f.2.2.2]⟩) m
    exact ⟨this.1, zero_dvd_iff.1 ((a d).1 this.2 0)⟩
  refine ⟨fun k g => F k g 0, fun k g => W k g 0, ⟨fun k => ⟨(f k).1.2.1 0, (w1 k).2.1 0, fun a b o => ⟨fun o' => ad (f k).1 a b (k1_m.2 ⟨o, o'⟩), ad (w1 k) a b (k1_m.2 ⟨o, by simp⟩)⟩,
    fun d m => ⟨(kl (w1 k) d m).1.1, (kl (w1 k) d m).1.2, (kl (f k).1 d m).2, (kl (w1 k) d m).2⟩, fun d o => ⟨fun o' => ?_, fun o' => ?_⟩⟩, fun d g o => ?_⟩, f1⟩
  · have := tn k d 1 (k1_m.2 ⟨o', o⟩)
    rw [pow_one, Nat.cast_one] at this
    beta_reduce
    rw [this]
    exact w2 k d (k1_m.2 ⟨o', o⟩)
  · beta_reduce
    rw [(f k).2.1, Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ => (tn _ d _ (k1_m.2 ⟨o', o⟩)).symm
  · have := f1 g (g⁻¹ * d * g)
    rw [← mul_assoc, mul_inv_cancel_left] at this
    convert dvd_sub (f1 d g) this using 1
    simp [ρ, o]
    ring
theorem exists_endomorphism_pullback_two_classes {N} {y : Fin (N + 2) → Y.Q} (fe : A.IsFreeProPOn₂ p y) : ∃ (T : CuspidalExtension.ProPSurfaceGroup p 1 (N + 1) Y.Q) (τ₀ s₀ : Y.Q →ₜ* Multiplicative ℤ_[p]), (∀ i : Fin N, τ₀ (T.c i.succ (ofAdd 1)) = 1 ∧ s₀ (T.c i.succ (ofAdd 1)) = 1) ∧ τ₀ (y 0) = ofAdd 1 ∧ s₀ (y 0) = 1 ∧
    ∀ τ s : Y.Q →* Multiplicative ℤ_[p], Continuous τ → Continuous s → ∃ π : Y.Q →ₜ* Y.Q, (∀ x, τ₀ (π x) = τ x) ∧ (∀ x, s₀ (π x) = s x) ∧ ∀ i, τ (y i) = 1 → s (y i) = 1 → π (y i) = 1 := by
  have : Pf Y.Q := {}
  have := (padicPowersInProPGroups_holds p).1
  obtain ⟨T, h⟩ := exists_isProPSurfaceGroup_genus_one_cusps fe
  choose f hf using fun k => exists_continuous_hom_map_basis fe (padicPowersInProPGroups_holds p).2.1 (Pi.mulSingle k (ofAdd 1))
  choose X hX using fun k => ((padicPowersInProPGroups_holds p).2.2 _ fe.1 (y k)).exists
  have e : ∀ k j t, f k (X j t) = if j = k then t else 1 := fun k j t => (DFunLike.congr_fun (continuous_hom_padicInt_ext_one ((f k).comp (X j)).toMonoidHom (if j = k then .id _ else 1) ((f k).comp _).continuous (by split_ifs; exacts [continuous_id, continuous_const])
    (by by_cases o : j = k <;> simp [hX, hf, o])) t).trans (by split_ifs <;> rfl)
  refine ⟨T, f 0, f 1, fun i => by simp [h, hf, Pi.mulSingle_apply, Fin.ext_iff], by simp [hf], by simp [hf], fun τ s c c' => (exists_continuous_hom_map_basis fe fe.1 fun i => X 0 (τ (y i)) * X 1 (s (y i))).imp fun π o => ⟨?_, ?_, fun i a b => by simp [o, a, b]⟩⟩
  exacts [A.mem_closed_subgroup_of_free_generators_mem fe (((f 0).comp π).toMonoidHom.eqLocus τ) (isClosed_eq ((f 0).comp π).continuous c) fun i => show f 0 (π _) = _ by simp [o, e],
    A.mem_closed_subgroup_of_free_generators_mem fe (((f 1).comp π).toMonoidHom.eqLocus s) (isClosed_eq ((f 1).comp π).continuous c') fun i => show f 1 (π _) = _ by simp [o, e]]
omit hp in
theorem k1_holds : K1 := by
  rintro p hp Y γ r S t ⟨g2, ⟨ct, tt, z, hz⟩, tc, cd⟩ ⟨_, K, τ₁, Nn, a, cl⟩ rfl kK τc τt sτ
  have : Pf Y.Q := {}
  have := (padicPowersInProPGroups_holds p).1
  let τ : Y.Q →* Multiplicative ℤ_[p] := τ₁.comp ((MonoidHom.id _).codRestrict _ fun _ => trivial)
  have cτ : Continuous τ := cl.1.2.1.comp (continuous_id.subtype_mk _)
  have lk : ∀ k x, x ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ τ₁ k ↔ (p : ℤ_[p]) ^ k ∣ (τ x).toAdd := fun k x => (mem_Lk_iff τ₁ k x).trans ⟨fun o => o.2, fun o => ⟨trivial, o⟩⟩
  replace τc : ∀ i, τ (S.c i (ofAdd 1)) = 1 := fun i => τc i 1 ⟨_, trivial⟩ (by simp [cu])
  replace tc : ∀ i, t (S.c i (ofAdd 1)) = 1 := fun i => by simpa [cu] using tc i 1
  let m : Multiplicative ℤ_[p] →* Multiplicative (ZMod p) := PadicInt.toZMod.toAddMonoidHom.toMultiplicative
  have km : ∀ x : ℤ_[p], (p : ℤ_[p]) ∣ x ↔ PadicInt.toZMod x = 0 := fun x => by rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  have lc : ∀ s : Y.Q →* Multiplicative ℤ_[p], Continuous s → IsLocallyConstant (m.comp s) := fun s c => let ⟨_, a, b⟩ := exists_locallyConstant_character_toZMod s c; (MonoidHom.ext b : _ = m.comp s) ▸ a
  let σ : Fin (r + 2 * γ - 2 + 2) ≃ Fin r ⊕ Fin γ ⊕ Fin γ := Fintype.equivOfCardEq (by simp; omega)
  obtain ⟨T, τ₀, s₀, z0, z1, z2, pb⟩ := exists_endomorphism_pullback_two_classes (Fe_cusps_succ_and_surface_generators S σ)
  have su := fun t => exists_cochain_dvd_coboundary_sub_two_mul_prod T (τ := τ₀.toMonoidHom) (s := s₀.toMonoidHom) τ₀.continuous s₀.continuous z0 (t := t)
  have uq : ∀ l l' : Y.Q →* Multiplicative (ZMod p), IsLocallyConstant l → IsLocallyConstant l' → (∀ i, l (S.a i) = l' (S.a i)) → (∀ i, l (S.b i) = l' (S.b i)) → (∀ i, l (S.c i (ofAdd 1)) = 1) → (∀ i, l' (S.c i (ofAdd 1)) = 1) → l = l' :=
    fun l l' a b c d e f => (S.univ _ (.of_card (n := 1) (by simp)) _ _ 1 (by simp [CuspidalExtension.rel, List.prod_ofFn])).unique ⟨a, c, d, e⟩ ⟨b, fun _ => rfl, fun _ => rfl, f⟩
  have u : ∀ (c : {l : Y.Q →* Multiplicative (ZMod p) // Continuous l ∧ t.ker ≤ l.ker}) x, c.1 x = c.1 (t x) := fun c x => by simpa [mul_inv_eq_one] using c.2.2 (show x * (t x)⁻¹ ∈ t.ker by simp [tt])
  have bj := (Nat.bijective_iff_injective_and_card fun (c : {l : Y.Q →* Multiplicative (ZMod p) // Continuous l ∧ t.ker ≤ l.ker}) i => c.1 (z i)).2 ⟨fun c c' k => Subtype.ext (MonoidHom.ext fun x => by
    rw [u, u c']; exact closure_minimal ((Subgroup.closure_le (c.1.eqLocus c'.1)).2 (Set.range_subset_iff.2 (congrFun k))) (isClosed_eq c.2.1 c'.2.1) (hz.le ⟨x, rfl⟩)), by simp [cd]⟩
  choose χ hχ using fun i => bj.2 (Pi.mulSingle i (ofAdd 1))
  have : ∀ i, ∃ s : Y.Q →ₜ* Multiplicative ℤ_[p], (∀ j, s (S.c j (ofAdd 1)) = 1) ∧ m.comp s.toMonoidHom = χ i := fun i => (surfaceUniversalProperty_holds p _ _ _ S _ (padicPowersInProPGroups_holds p).2.1 (fun j => ofAdd (((χ i).1 (S.a j)).toAdd.val : ℤ_[p]))
    (fun j => ofAdd (((χ i).1 (S.b j)).toAdd.val : ℤ_[p])) 1 (by simp [CuspidalExtension.rel, List.prod_ofFn])).exists.imp fun s o => ⟨o.2.2, uq _ _ (lc _ s.continuous) ((IsLocallyConstant.iff_continuous _).2 (χ i).2.1)
      (fun j => by simp [m, o.1, -ZMod.natCast_val, ZMod.natCast_zmod_val]) (fun j => by simp [m, o.2.1, -ZMod.natCast_val, ZMod.natCast_zmod_val]) (fun j => by simp [o.2.2]) fun j => (χ i).2.2 (tc j)⟩
  choose s s1 s2 using this
  have s3 : ∀ i x, m (s i x) = (χ i).1 x := fun i => DFunLike.congr_fun (s2 i)
  have hz' : ∀ {e : Y.Q → ℤ_[p]} {τ s : Y.Q →* Multiplicative ℤ_[p]} {π : Y.Q →ₜ* Y.Q}, (∀ x, τ₀ (π x) = τ x) → (∀ x, s₀ (π x) = s x) → (∀ g h, (p : ℤ_[p]) ∣ e (g * h) - (e g + e h - 2 * (s₀ g).toAdd * (τ₀ h).toAdd)) → ∀ x y,
      PadicInt.toZMod (e (π (x * y))) = PadicInt.toZMod (e (π x)) + PadicInt.toZMod (e (π y)) - 2 * (m.comp s x).toAdd * (m.comp τ y).toAdd := fun {_ _ _ π} a b c x y => by simpa [m, km, a, b, sub_eq_zero, map_ofNat] using c (π x) (π y)
  have n2 : (2 : ZMod p) ≠ 0 := fun o => PadicInt.prime_p.not_dvd_one (k1_2 Y ((km _).2 (by simpa [map_ofNat] using o)))
  obtain ⟨i, ne⟩ : ∃ i, ∑ k, ((m (τ (S.a k))).toAdd * ((χ i).1 (S.b k)).toAdd - (m (τ (S.b k))).toAdd * ((χ i).1 (S.a k)).toAdd) ≠ 0 := by
    by_contra! n
    let L : Option (Fin γ) → Y.Q →* Multiplicative (ZMod p) := fun i => i.elim (m.comp τ) fun i => χ i
    refine not_linearIndependent_of_isotropic (fun i k => (L i (S.a k)).toAdd) (fun i k => (L i (S.b k)).toAdd) ?_ (Fintype.linearIndependent_iff.2 fun c o => ?_)
    · rintro (_ | i) (_ | j)
      · simp [mul_comm]
      · exact n j
      · exact neg_eq_zero.1 ((Finset.sum_neg_distrib _).symm.trans ((Finset.sum_congr rfl fun k _ => by simp [L]; ring).trans (n i)))
      obtain ⟨e, -, -, h⟩ := su _ z1 ((dvd_zero _).trans (congrArg toAdd z2).symm.dvd)
      obtain ⟨π, a, b, -⟩ := pb (s i).toMonoidHom (s j).toMonoidHom (s i).continuous (s j).continuous
      have h := hz' a b h
      have := two_mul_symplecticSum_add_sum_cusps_eq_zero _ _ (fun x => PadicInt.toZMod (e 0 (π x))) h (t ∘ S.a) (t ∘ S.b) (fun k => t (S.c k (ofAdd 1))) (by simpa [CuspidalExtension.rel, map_list_prod, List.map_ofFn, Function.comp_def, -List.ofFn_succ] using congrArg t S.one) (by simp [tc])
      simpa [s3, ← u, tc, n2, L, show PadicInt.toZMod (e 0 1) = 0 by simpa using h 1 1] using this
    have : ∀ x, ∑ i, c i * (L i x).toAdd = 0 := fun x => by
      have k : ∀ x, ((∏ i, L i ^ (c i).val) x).toAdd = ∑ i, c i * (L i x).toAdd := fun x => by simp [toAdd_prod]
      rw [← k, uq (∏ i, L i ^ (c i).val) 1 (Finset.prod_induction _ (fun f : Y.Q →* Multiplicative (ZMod p) => IsLocallyConstant f) (fun _ _ a b => a.mul b) (.const 1) fun i _ => IsLocallyConstant.comp (f := L i)
        (by cases i; exacts [lc τ cτ, (IsLocallyConstant.iff_continuous _).2 (χ _).2.1]) (· ^ (c i).val)) (.const 1) (fun j => toAdd.injective ((k _).trans (by simpa using congrFun o (.inl j))))
        (fun j => toAdd.injective ((k _).trans (by simpa using congrFun o (.inr j)))) (fun j => toAdd.injective ((k _).trans (by simp [L, τc, ← s2, s1]))) fun _ => rfl]; rfl
    have c1 : ∀ j, c (some j) = 0 := fun j => by simpa [L, show τ (z j) = 1 from τt.2.2 _ (hz.ge (subset_closure (Subgroup.subset_closure ⟨j, rfl⟩))), show ∀ i, (χ i).1 (z j) = _ from fun i => congrFun (hχ i) j, Pi.mulSingle_apply, apply_ite toAdd] using this (z j)
    obtain ⟨d, k⟩ := sτ (ofAdd 1)
    exact Option.forall.2 ⟨by simpa [L, c1, m, show τ d = _ from k] using this d, c1⟩
  have mV : ∀ x, x ∈ (χ i).1.ker ↔ (p : ℤ_[p]) ^ 1 ∣ (s i x).toAdd := fun x => by rw [pow_one, km, ← s2]; rfl
  refine ⟨⟨(χ i).1.ker, (isOpen_discrete {1}).preimage (χ i).2.1⟩, (χ i).2.2, fun v d d1 d2 => ?_⟩
  obtain ⟨π, p1, p2, p3⟩ := pb τ (s i).toMonoidHom cτ (s i).continuous
  replace p2 : ∀ x, s₀.toMonoidHom (π x) = s i x := p2
  replace p1 : ∀ x, τ₀.toMonoidHom (π x) = τ x := p1
  replace p3 : ∀ j : Fin r, π (S.c j.succ (ofAdd 1)) = 1 := fun j => by simpa [τc, s1] using p3 (σ.symm (.inl j))
  obtain ⟨e, w, ⟨A, B⟩, h⟩ := su (π d) ((p1 d).trans d1) (p2 d ▸ (mV d).1 d2)
  have kπ : ∀ x ∈ K, π x = 1 := fun x o => Subgroup.topologicalClosure_minimal (t := π.toMonoidHom.ker) _ (Subgroup.normalClosure_le_normal (Set.range_subset_iff.2 fun j => by simp [p3])) (isClosed_singleton.preimage π.continuous) (kK o)
  have e1 := fun k => ((A k).2.2.2.1 1 (one_mem _)).2.2
  obtain ⟨c, hc⟩ := (padicInt_isUnit_of_not_prime_dvd (x := e 0 (π (S.c 0 (ofAdd 1)))) fun o => ne (by simpa [Fin.sum_univ_succ, p3, e1, (km _).1 o, n2, s3] using two_mul_symplecticSum_add_sum_cusps_eq_zero _ _ (fun x => PadicInt.toZMod (e 0 (π x))) (hz' (s := (s i).toMonoidHom) p1 p2 h) _ _ _ S.one (by simp [s1]))).exists_left_inv
  have kl : ∀ k, K ≤ CurveTowers.T.B.CharacterLevelSubgroup₂ τ₁ k := fun k x o => (lk k x).2 (by simp [← p1, kπ x o])
  refine ⟨fun k x => v * c * e k (π x), fun k x => v * c * w k (π x), fun k => ⟨⟨le_inf (kl k) fun x o => (mV x).2 (by simp [← p2, kπ x o]), ⟨(((A k).1.comp π.continuous).const_mul _).continuousOn, fun x o y _ => by
      beta_reduce; rw [map_mul, ((A k).2.2.1 _ _ (p1 x ▸ (lk k x).1 o.1)).1 (p2 x ▸ (mV x).1 o.2), mul_add]⟩, fun x o => by simp [kπ x o, e1]⟩, ⟨kl k, ⟨(((A k).2.1.comp π.continuous).const_mul _).continuousOn, fun x o y _ => by
      beta_reduce; rw [map_mul, ((A k).2.2.1 _ _ (p1 x ▸ (lk k x).1 o)).2, mul_add]⟩, fun x o => by simp [kπ x o, e1]⟩, fun x o => ?_⟩, fun q => ?_⟩
  · have q := (A k).2.2.2.2 (π x) (p2 x ▸ (mV x).1 o)
    simp only [lk, ← p1, ← mul_sub, ← Finset.mul_sum, map_mul π, map_inv π, map_pow π]
    exact ⟨fun o => (q.1 o).mul_left _, fun o => congrArg _ (q.2 o)⟩
  convert (B (π (S.c 0 (ofAdd 1))) (π q)⁻¹ ((p2 _).trans (s1 _ _))).mul_left (v * c) using 1
  simp only [cu, map_mul π, map_inv π, inv_inv, p1, τc, toAdd_one]
  linear_combination v * hc
end ProPGrothendieck.CurveTowers.W
