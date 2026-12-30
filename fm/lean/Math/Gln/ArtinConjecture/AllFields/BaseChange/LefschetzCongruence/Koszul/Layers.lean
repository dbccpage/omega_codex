import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Koszul.Defs
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Koszul.Cone
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Koszul.BalancedProduct
noncomputable section
namespace ArtinAllFields.Tr
open CategoryTheory Opposite
set_option backward.isDefEq.respectTransparency false

namespace SimplicialKoszul
variable {N : ℕ} [NeZero N] (K : ℕ) [NeZero K]

def res (γ : ZMod N) : Fin K := .ofNat K γ.val

variable {K}

theorem res_cast (h : K ∣ N) (i : ℕ) : (res K (i : ZMod N)).1 = i % K := by
  rw [res, Fin.val_ofNat, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h]

theorem res_val (h : K ∣ N) (j : Fin K) : res K (j.1 : ZMod N) = j := Fin.ext ((res_cast h _).trans (Nat.mod_eq_of_lt j.2))

theorem res_sub (h : K ∣ N) (γ : ZMod N) : res K (γ - (K : ZMod N)) = res K γ := by
  obtain ⟨i, hi⟩ := ZMod.natCast_zmod_surjective (γ - (K : ZMod N))
  rw [← hi, ← eq_sub_iff_add_eq.1 hi, ← Nat.cast_add, Fin.ext_iff, res_cast h, res_cast h, Nat.add_mod_right]

theorem exists_res {α : Type} {a : ZMod N → α} (h : ∀ γ, a (γ - K) = a γ) : ∃ b : Fin K → α, a = fun γ => b (res K γ) := by
  have : Function.Periodic (fun i : ℕ => a i) K := fun i => by simpa using (h (i + K)).symm
  exact ⟨fun j => a j.1, funext fun γ => ((this.map_mod_nat γ.val).trans (congrArg a γ.natCast_zmod_val)).symm⟩

theorem prod_res {L : ℕ} (h : L * K = N) {M : Type} [CommMonoid M] (F : ℕ → Fin K → M) :
    ∏ γ : ZMod N, F γ.val (res K γ) = ∏ j : Fin K, ∏ l ∈ .range L, F (K * l + j) j := by
  have : ∏ γ : ZMod N, F γ.val (res K γ) = ∏ i : Fin N, F i (.ofNat K i) := by
    obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N); rfl
  subst h
  rw [this, ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type_right]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.prod_range]
  exact Finset.prod_congr rfl fun l _ => congrArg₂ F (add_comm j.1 (K * l))
    (Fin.ext ((Nat.add_mul_mod_self_left j K l).trans (Nat.mod_eq_of_lt j.2)))

end SimplicialKoszul

variable {p n r k : ℕ} [Fact p.Prime] {κ : Type} [Field κ] {Λ : Type} [CommGroup Λ] {σ : MulAut Λ} (T : Tower p κ n σ)
  (m : Fin (r + 2) → κˣ × Λ) {d : SimplexCategoryᵒᵖ}

namespace SimplicialKoszul

theorem g_mk (c : ℕ) (a) (x : T.X.V.obj d) :
    ((T.cut m).g ^ c).hom.hom.app d (mk T m a x) = mk T m (fun γ => a (γ - c)) (T.g ^ c • x) := by rw [T.cut_g_pow]; rfl

theorem ρ_mk (t : Λ) (a) (x : T.X.V.obj d) : ((T.cut m).ρ t).hom.hom.app d (mk T m a x) = mk T m a (T.ρ t • x) := by
  show mk T m (fun γ => a (γ - (0 : ℕ))) (T.ρ t • x) = _
  simp only [Nat.cast_zero, sub_zero]

theorem smul_null {a : ZMod (p ^ n) → (d.unop ⟶ .mk (r + 2))} (γ) (h : Null (a γ)) (x : T.X.V.obj d) (c : κˣ) :
    c • mk T m a x = mk T m a x := by
  rw [smul_mk, eq_comm, mk_eq]
  refine ⟨fun δ => (if δ = γ then c else 1, 1), fun δ => ?_, by simp [push]⟩
  dsimp only
  split_ifs with e
  exacts [e ▸ .null _ h h, .refl _]

theorem push_res (hk : k ≤ n) (μ : Fin (p ^ k) → κˣ × Λ) (x : (fix (T.g ^ p ^ k)).V.obj d) : push T (fun γ => μ (res _ γ)) x.1 =
    (move (T.act k) (∏ j, (μ j).1 ^ p ^ (n - k)) (∏ j, (σ ^ j.1) (μ j).2) x).1 := by
  show _ = (∏ j, (μ j).1 ^ p ^ (n - k)) • T.ρ (layerNorm p n σ k (∏ j, (σ ^ j.1) (μ j).2)) • x.1
  rw [push, prod_res (pow_sub_mul_pow p hk) fun _ j => (μ j).1, prod_res (pow_sub_mul_pow p hk) fun i j => (σ ^ i) (μ j).2,
    map_prod (layerNorm p n σ k)]
  simp [layerNorm, pow_add, pow_mul]

def ins (hk : k ≤ n) (d : SimplexCategoryᵒᵖ) (a : Fin (p ^ k) → (d.unop ⟶ .mk (r + 2))) (x : (fix (T.g ^ p ^ k)).V.obj d) :
    (fix ((T.cut m).g ^ p ^ k)).V.obj d :=
  ⟨mk T m (fun γ => a (res _ γ)) x.1,
    (g_mk T m _ _ _).trans (congrArg₂ (mk T m) (funext fun γ => congrArg a (res_sub (pow_dvd_pow p hk) γ)) x.2)⟩

theorem fixed_or_exists_ins_eq (hk : k ≤ n) (d) (y : (fix ((T.cut m).g ^ p ^ k)).V.obj d) : (∀ c : κˣ, c • y = y) ∨ ∃ a x, ins T m hk d a x = y := by
  obtain ⟨y, hy⟩ := y
  obtain ⟨a, x, rfl, ha⟩ : ∃ a x, y = mk T m a x ∧ ∀ γ δ μ, Glue m (a γ) μ (a δ) → a γ = a δ := by
    obtain ⟨a, x, rfl⟩ := mk_surjective T m y
    let s : Setoid (d.unop ⟶ .mk (r + 2)) :=
      ⟨fun a b => ∃ μ, Glue m a μ b, fun a => ⟨_, .refl a⟩, fun ⟨_, h⟩ => ⟨_, h.symm⟩, fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.trans h'⟩⟩
    have this γ : ∃ μ, Glue m (a γ) μ (Quotient.mk s (a γ)).out := s.symm (Quotient.mk_out (a γ))
    choose μ hμ using this
    exact ⟨_, _, (mk_eq T m).2 ⟨μ, hμ, rfl⟩, fun γ δ ν h => congrArg _ (Quotient.out_equiv_out.1 ⟨ν, h⟩)⟩
  by_cases h : ∃ γ, Null (a γ)
  · exact .inl fun c => Subtype.ext (smul_null T m _ h.choose_spec x c)
  obtain ⟨μ, hμ, e⟩ := (mk_eq T m).1 ((g_mk T m _ a x).symm.trans hy)
  have per γ := ha _ _ _ (hμ γ)
  obtain rfl : μ = 1 := funext fun γ => (hμ γ).unique (by rw [per]; exact .refl _) fun h' => h ⟨_, h'⟩
  obtain ⟨b, rfl⟩ := exists_res per
  exact .inr ⟨b, ⟨x, (e.trans (push_one ..)).symm⟩, rfl⟩

variable {R : Type} [CommRing R]

theorem layer_iso (hk : k ≤ n) {χ : κˣ →* R} (hχ : ∃ c, IsUnit (χ c - 1)) (θ : Fin (p ^ k) → κˣ × Λ →* MonoidAlgebra R Λ)
    (hθ : ∀ j μ, θ j μ = MonoidAlgebra.single ((σ ^ j.1) μ.2) (χ (μ.1 ^ p ^ (n - k)))) :
    Nonempty ((multi m θ).simplicialTensor (lin χ (T.act k)) ≅ lin χ ((T.cut m).act k)) := by
  have hr := res_val (pow_dvd_pow p hk)
  have H (μ : Fin (p ^ k) → κˣ × Λ) :
      ∏ j, θ j (μ j) = MonoidAlgebra.single (∏ j, (σ ^ j.1) (μ j).2) (χ (∏ j, (μ j).1 ^ p ^ (n - k))) := by
    simp only [hθ, MonoidAlgebra.prod_single, map_prod]
  refine nonempty_ten_lin_iso_lin χ _ _ hχ _ (ins T m hk) (fun _ _ _ _ _ => rfl)
    (fun d a c t x => Subtype.ext (congrArg (fun y : (space T m).V.obj d => c • y) (ρ_mk T m (layerNorm p n σ k t) (fun γ => a (res _ γ)) x.1)).symm)
    (fun d a x ⟨j, h⟩ c => Subtype.ext (smul_null T m (a := fun γ => a (res _ γ)) j.1 (by rwa [hr]) x.1 c))
    (fun d a s b ⟨μ, h, e⟩ => ⟨_, _, e.trans (H μ), fun x =>
      Subtype.ext ((mk_eq T m).2 ⟨fun γ => μ (res _ γ), fun γ => h _, (push_res T hk μ x).symm⟩)⟩) (fixed_or_exists_ins_eq T m hk) fun d a b x y e => ?_
  obtain ⟨μ, hμ, e⟩ := (mk_eq T m).1 (congrArg Subtype.val e)
  obtain ⟨ν, hν⟩ : ∃ ν : Fin (p ^ k) → _, ∀ j, Glue m (a j) (ν j) (b j) := ⟨fun j => μ j.1, fun j => by simpa only [hr] using hμ j.1⟩
  by_cases h : ∃ j, Null (a j)
  · exact .inl ⟨h, h.imp fun j => (hν j).isNull⟩
  obtain rfl : μ = fun γ => ν (res _ γ) := funext fun γ => (hμ γ).unique (hν _) fun h' => h ⟨_, h'⟩
  exact .inr ⟨_, _, ⟨ν, hν, (H ν).symm⟩, Subtype.ext (e.trans (push_res T hk ν x))⟩

variable [CharP κ p]

theorem isUnit_teich (hp : p ≠ 2) : IsUnit (teich p κ (-1) - 1) := by
  refine WittVector.isUnit_of_coeff_zero_ne_zero _ (show WittVector.constantCoeff (teich p κ (-1) - 1) ≠ 0 from ?_)
  rw [map_sub, map_one, sub_ne_zero]
  exact Ring.neg_one_ne_one_of_char_ne_two (R := κ) (by rwa [ringChar.eq κ p])

def elt (φ : WittVector p κ →+* R) : MonoidAlgebra R Λ := ∑ j, MonoidAlgebra.single (m j).2 (φ (teich p κ (m j).1))

theorem exists_elt_eq_of_mem_closure (hp : p ≠ 2) (φ : WittVector p κ →+* R) {f : MonoidAlgebra R Λ}
    (hf : f ∈ AddSubmonoid.closure (Set.range fun x : κˣ × Λ => MonoidAlgebra.single x.2 (φ (teich p κ x.1)))) :
    ∃ (r : ℕ) (m : Fin (r + 2) → κˣ × Λ), elt m φ = f := by
  induction hf using AddSubmonoid.closure_induction_left with
  | zero =>
    have : teich p κ (-1) = -1 := (isUnit_teich hp).mul_left_cancel (by rw [sub_mul, ← map_mul]; simp)
    exact ⟨0, ![(1, 1), (-1, 1)], by simp [elt, this]⟩
  | add_left x hx y _ ih =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨r, m, rfl⟩ := ih
    exact ⟨r + 1, Fin.cons x m, Fin.sum_univ_succ _⟩

theorem teichRoot_pow [PerfectRing κ p] (j : ℕ) (b : κˣ) : teichRoot p κ j (b ^ p ^ j) = teich p κ b := by
  have H (b : κˣ) : (WittVector.frobeniusEquiv p κ).symm (teich p κ (b ^ p)) = teich p κ b := by
    rw [RingEquiv.symm_apply_eq]
    ext i
    refine .trans ?_ (WittVector.coeff_frobenius_charP p _ i).symm
    cases i
    exacts [rfl, (zero_pow (NeZero.ne p)).symm]
  induction j with
  | zero => rw [pow_zero, pow_one]; rfl
  | succ j h =>
    rw [← h, teichRoot, pow_succ, pow_succ, pow_mul]
    exact congrArg ((WittVector.frobeniusEquiv p κ).symm ^ j : WittVector p κ ≃+* WittVector p κ) (H _)

end SimplicialKoszul

theorem Tower.isKoszul_cut [CharP κ p] [PerfectRing κ p] (hp : p ≠ 2) {R : Type} [CommRing R] (φ : WittVector p κ →+* R) (hk : k ≤ n) :
    IsKoszul ((List.range (p ^ k)).map fun j => MonoidAlgebra.mapDomainRingHom _ (σ ^ j).toMonoidHom (SimplicialKoszul.elt m φ))
      (T.H φ k) ((T.cut m).H φ k) := by
  let θ (j : Fin (p ^ k)) : κˣ × Λ →* MonoidAlgebra R Λ :=
    MonoidAlgebra.singleHom.comp (((φ : WittVector p κ →* R).comp (teich p κ)).prodMap (σ ^ j.1).toMonoidHom)
  obtain ⟨e⟩ := SimplicialKoszul.layer_iso T m hk (χ := (φ : WittVector p κ →* R).comp (teichRoot p κ (n - k)))
    ⟨(-1) ^ p ^ (n - k), by rw [MonoidHom.comp_apply, SimplicialKoszul.teichRoot_pow]; simpa using (SimplicialKoszul.isUnit_teich hp).map φ⟩ θ
    fun j μ => by rw [MonoidHom.comp_apply _ (teichRoot ..), SimplicialKoszul.teichRoot_pow]; rfl
  have H := SimplicialKoszul.isKoszul_congr (F := T.H φ k) (F' := (T.cut m).H φ k) (SimplicialKoszul.isKoszul_multi m _ θ e) (fun i => (SimplicialKoszul.lin_homology _ _ i).some)
    fun i => (SimplicialKoszul.lin_homology _ _ i).some
  convert H using 1
  refine List.ext_getElem (by simp) fun i _ _ => ?_
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, SimplicialKoszul.elt, map_sum]
  simp [θ]

end ArtinAllFields.Tr
