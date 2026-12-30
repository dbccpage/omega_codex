import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Acyclic.CechAnnihilator
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Acyclic.Liouville
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Acyclic.Koszul
noncomputable section
open Set Module
open scoped Real ComplexOrder NNReal
namespace ArtinSoluble.Z.K.CechAcyclicity
variable {J I I' : Type} [Fintype J] {v : Valuation ℂ ℝ≥0} {D : AddSubgroup (J → ℂ)} {L L' : Submodule ℤ (J → ℂ)}
  {H H' H'' : Matrix J J ℂ} {y : AddChar L ℂ} {f g G : (J → ℂ) → ℂ} {x z : J → ℂ}

variable (v D) in
def Pair (y : AddChar L ℂ) (H H' : Matrix J J ℂ) : AddSubmonoid ((J → ℂ) → (J → ℂ) → ℂ) :=
  .closure {F | ∃ f ∈ IntegralThetaSubgroup v D L H y, ∃ g ∈ IntegralThetaSubgroup v D L H' 1, F = fun x z => f (z + x) * g (z - x)}

theorem mem_pair (hf : f ∈ IntegralThetaSubgroup v D L H y) (hg : g ∈ IntegralThetaSubgroup v D L H' 1) : (fun x z => f (z + x) * g (z - x)) ∈ Pair v D y H H' :=
  AddSubmonoid.subset_closure ⟨f, hf, g, hg, rfl⟩

theorem pair_ind {A σ : Type} [AddCommGroup A] [SetLike σ A] [AddSubmonoidClass σ A] {S : σ} {F} (hF : F ∈ Pair v D y H H')
    (e : ((J → ℂ) → (J → ℂ) → ℂ) → A) (he : ∀ a b, e (a + b) = e a + e b)
    (h : ∀ f ∈ IntegralThetaSubgroup v D L H y, ∀ g ∈ IntegralThetaSubgroup v D L H' 1, (e fun x z => f (z + x) * g (z - x)) ∈ S) : e F ∈ S := by
  induction hF using AddSubmonoid.closure_induction with
  | mem _ m => obtain ⟨f, hf, g, hg, rfl⟩ := m; exact h f hf g hg
  | zero => rw [show e 0 = 0 from (AddMonoidHom.mk' e he).map_zero]; exact zero_mem _
  | add _ _ _ _ a b => rw [he]; exact add_mem a b

theorem pair_mul {F F' K K' M M'} (h : F ∈ Pair v D (1 : AddChar L ℂ) H H') (h' : F' ∈ Pair v D y K K') (e : H + K = M)
    (e' : H' + K' = M') : F * F' ∈ Pair v D y M M' :=
  pair_ind h (· * F') (fun _ _ => add_mul _ _ _) fun f hf g hg => pair_ind h' (_ * ·) (mul_add _) fun f' hf' g' hg' => by
    convert mem_pair (in_mul hf hf' e) (in_mul hg hg' e') using 1
    ext; exact mul_mul_mul_comm _ _ _ _

theorem Good.split (good : Good v D L) (hH : IsPol L H) (hf : f ∈ IntegralThetaSubgroup v D L H 1) (hg : g ∈ IntegralThetaSubgroup v D L H 1) [Fintype I]
    {d : I → Ch v D L} (e : 2 • H = H') (hI : ∀ f ∈ IntegralThetaSubgroup v D L H' 1, f ∈ ChartIdealDegree d H') : ∃ G : I → (J → ℂ) → (J → ℂ) → ℂ,
      (∀ i, G i ∈ Pair v D (1 : AddChar L ℂ) (H' - (d i).H) H') ∧ ∀ x z, ∑ i, G i x z * (d i).f (z + x) = g (x + x) * f (z + z) := by
  subst e
  obtain ⟨s, b, hs, hb, he⟩ := good.gens (hH.nsmul two_ne_zero)
  choose a ha ea using fun u => hI _ (hb u)
  refine ⟨_, fun i => sum_mem (t := s) fun u hu => mem_pair (ha u i) (g := fun w => f (u + w) * g (u - w))
    ⟨mul_add_sub_mem_normalisedTheta_right hf.1 hg.1 u, fun w hw => v_mul (hf.2 _ (add_mem (hs u hu) hw)) (hg.2 _ (sub_mem (hs u hu) hw))⟩, fun x z => ?_⟩
  have := he _ (mul_add_sub_mem_normalisedTheta hf.1 hg.1 (z - x)) (z + x)
  rw [add_add_sub_cancel, add_sub_sub_cancel, mul_comm] at this
  simp only [this, ea, Finset.sum_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; congr! 2; ring

def Bd (y : AddChar L ℂ) (d : I → Ch v D L) (M r : ℕ) : Submodule v.integer ({s : List I // s.length = r} × (J → ℂ) → ℂ) where
  carrier := {C | ∃ c : List I → (J → ℂ) → ℂ, (∀ s, s.length + 1 = r → c s ∈ Sec y (s.map d)) ∧
    ∀ s z, eqn (s.1.map d) z ≠ 0 → C (s, z) = eqn (s.1.map d) z ^ M * cob (c · z) s.1}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨c, h, e⟩ ⟨c', h', e'⟩ => ⟨c + c', fun s hs => add_mem (h s hs) (h' s hs), fun s z n => by
    simp [e s z n, e' s z n, cob_add, mul_add]⟩
  smul_mem' := fun a C ⟨c, h, e⟩ => ⟨a.1 • c, fun s hs => sec_smul a.2 (h s hs), fun s z n => by
    show a.1 * C _ = _; simp [e s z n, cob_mul, mul_left_comm]⟩

theorem prod_pow (d : I → Ch v D L) (m : ℕ) (s : List I) : (s.map fun i => (d i).f z ^ m).prod = eqn (s.map d) z ^ m := by
  induction s with
  | nil => simp [eqn]
  | cons i s ih => simp [ih, mul_pow]

theorem homotopy (d : I → Ch v D L) {M r : ℕ} (u : Bool → ℂ) (hu : ∀ b, v (u b) ≤ 1) (ω : List (Bool × I) → (J → ℂ) → ℂ)
    (hS : ∀ t, t.length = r → ω t ∈ IntegralThetaSubgroup v D L (M • deg (t.map (d ·.2))) y)
    (hN : ∀ t z, t.length = r + 1 → koszulCoboundary (fun p => u p.1 * (d p.2).f z ^ M) (ω · z) t = 0) :
    (fun p => u false * u true * (u false ^ r * ω (p.1.1.map (true, ·)) p.2 - u true ^ r * ω (p.1.1.map (false, ·)) p.2)) ∈
      Bd y d M r := by
  let c (t : List (Bool × I)) (z) := u false * u true * ((t.map fun p => u (!p.1) / (d p.2).f z ^ M).prod * ω t z)
  have e (t : List (Bool × I)) (z) :
      (t.map fun p => u (!p.1) / (d p.2).f z ^ M).prod = (t.map fun p => u (!p.1)).prod / eqn (t.map (d ·.2)) z ^ M := by
    induction t with
    | nil => simp [eqn]
    | cons i s ih => simp [ih, mul_pow, div_mul_div_comm]
  have sub {s : List I} {t : List (Bool × I)} (h : ∀ p ∈ t, ∃ i ∈ s, p = (false, i) ∨ p = (true, i)) : t.map (d ·.2) ⊆ s.map d :=
    List.forall_mem_map.2 fun p hp => by obtain ⟨i, hi, rfl | rfl⟩ := h p hp <;> exact List.mem_map_of_mem hi
  refine ⟨prism (false, ·) (true, ·) c, fun s hs => prism_mem fun t ht l => sec_mono (sub ht) ?_, fun ⟨s, hs⟩ z n => ?_⟩
  · refine mem_sec (List.ne_nil_of_length_pos (by simp [l])) M (in_smul (v_mul (v_mul (hu false) (hu true))
      (v.integer.list_prod_mem (l := t.map fun p => u (!p.1)) (List.forall_mem_map.2 fun _ _ => hu _))) (hS t (by omega))) fun z _ => ?_
    simp only [c, e, Pi.smul_apply, smul_eq_mul]; ring
  have : prism (false, ·) (true, ·) (cob c) s ∈ NullFunctions (s.map d) := prism_mem fun t ht l z n => by
    rw [cob_apply, cob_mul, cob_prod (θ := fun p => u p.1 * (d p.2).f z ^ M), hN t z (by omega), mul_zero]
    rintro ⟨b, i⟩ hp
    have : (d i).f z ≠ 0 := eqn_ne.1 n _ (sub ht (List.mem_map.2 ⟨_, hp, rfl⟩))
    cases b <;> simp only [Bool.not_false, Bool.not_true] <;> field_simp
  dsimp only at n ⊢
  rw [← cob_apply, cob_prism]
  simp only [Pi.sub_apply, this z n]
  simp only [c, e]
  simp only [List.map_map, Function.comp_def, List.map_const', List.prod_replicate, hs, Bool.not_false, Bool.not_true]
  field_simp; ring

theorem killed_std [Fintype I] (good : Good v D L) (t : Triv y L') (good' : Good v D L') {κ : ℂ} (hκ : v κ ≤ 1) (far : Far v D y κ)
    (hH : IsPol L H) {b : I → (J → ℂ) → ℂ} (hb : ∀ i, b i ∈ IntegralThetaSubgroup v D L H 1) {d : I → Ch v D L} (dH : ∀ i, (d i).H = 4 • H)
    (df : ∀ i z, b i (z + z) = (d i).f z) (hd : Covers v D fun i => (d i).f) : Killed κ y d := by
  classical
  intro r c cS cN
  have dg {P : Type} (e : P → I) (s : List P) : deg (s.map fun p => d (e p)) = s.length • 4 • H := by
    simp only [deg, List.map_map, Function.comp_def, dH, List.map_const', List.sum_replicate]
  obtain ⟨m, hm, hC⟩ := exists_pow cS
  obtain ⟨M, hM, hI⟩ := good.strong (fun i => (d i).pow hm) (hd.pow m) (hH.nsmul four_ne_zero) m
  let W := Pair v D (1 : AddChar L ℂ) (M • 4 • H - m • 4 • H) (M • 4 • H)
  have (j k : I) := good.split (hH.nsmul (m := 2 * M) (by omega)) (in_pow (hb k) _) (in_pow (hb j) _) (by module) hI
  simp only [Ch.pow, dH, Pi.pow_apply, df] at this
  choose G hG eG using this
  let ω {P : Type} (G : P → I → (J → ℂ) → (J → ℂ) → ℂ) (t : List P) (x z) :=
    lin (fun p i => G p i x z) (fun s => eqn (s.map d) (z + x) ^ m * c s (z + x)) t
  have mem {P : Type} {G : P → I → _} (hG : ∀ p i, G p i ∈ W) {t : List P} (ht : t.length = r) :
      ω G t ∈ Pair v D y (r • M • 4 • H) (r • M • 4 • H) := by
    have := lin_mem (g := G) (t := t) (C := fun s x z => eqn (s.map d) (z + x) ^ m * c s (z + x) * 1)
      (fun n => Pair v D y (m • r • 4 • H + n • (M • 4 • H - m • 4 • H)) (n • M • 4 • H))
      (fun p i n a ha => pair_mul (hG p i) ha (by module) (by module)) fun s hs =>
        mem_pair (in_cast (hC s (hs.trans ht)) (by rw [dg (fun i => i), hs, ht]; module)) (in_cast in_one (zero_smul _ _).symm)
    rw [ht, show m • r • 4 • H + r • (M • 4 • H - m • 4 • H) = r • M • 4 • H by module] at this
    convert this using 1
    ext; simp only [ω, lin_apply, mul_one]
  have key {x} (hx : x ∈ D) (G : Bool → I → I → (J → ℂ) → (J → ℂ) → ℂ) (hG : ∀ b k i, G b k i ∈ W) (u : Bool → ℂ)
      (hu : ∀ b, v (u b) ≤ 1) (e : ∀ b k z, ∑ i, G b k i x z * (d i).f (z + x) ^ m = u b * (d k).f z ^ (2 * M)) :
      (fun p => u false * u true * (u false ^ r * ω (G true) p.1.1 x p.2 - u true ^ r * ω (G false) p.1.1 x p.2)) ∈
        Bd y d (2 * M) r := by
    have := homotopy (y := y) (M := 2 * M) (r := r) d u hu (fun t => ω (fun p => G p.1 p.2) t x) (fun t ht => ?_) fun t z ht => ?_
    · simpa only [ω, lin_map] using this
    · refine pair_ind (mem (fun p : Bool × I => hG p.1 p.2) ht) (· x) (fun _ _ => rfl) fun f hf g hg => in_cast
        ⟨mul_add_sub_mem_normalisedTheta hf.1 hg.1 x, fun z hz => v_mul (hf.2 _ (add_mem hz hx)) (hg.2 _ (sub_mem hz hx))⟩ ?_
      rw [dg, ht]; module
    · simp only [← e, ω]
      rw [koszulCoboundary_linear_change (g := fun (p : Bool × I) i => G p.1 p.2 i x z)]
      refine lin_zero fun s hs => ?_
      simp only [← prod_pow]
      rw [koszulCoboundary_prod_mul, prod_pow, ← cob_apply]
      by_cases n : eqn (s.map d) (z + x) = 0
      · simp [n, hm]
      · rw [cN s (by omega) _ n, mul_zero]
  obtain ⟨j, hj⟩ := hd.tube 0 D.zero_mem
  have h1 := liouville t good' far (Bd y d (2 * M) r) (fun i => (d i).pow (m := 2 * M * (r + 1)) (by simp; omega)) (hd.pow _)
    (fun j x p => (d j).f x ^ (2 * M) * ω (G j) p.1.1 x p.2)
    (fun j p => mul_mem_normalisedTheta (in_pow (d j).mem (2 * M)).1
      (pair_ind (mem (hG j) p.1.2) (fun F x => F x p.2) (fun _ _ => rfl) fun f hf g hg => mul_add_sub_mem_normalisedTheta_right hf.1 hg.1 p.2)
      (by simp only [Ch.pow, dH]; module))
    (fun x hx i j => by
      convert key hx (fun b => G (bif b then j else i)) (fun _ => hG _) (fun b => (d (bif b then j else i)).f x ^ (2 * M))
        (fun _ => (in_pow (d _).mem _).2 x hx) (fun _ _ => eG _ _ _) using 1
      ext p; simp only [Ch.pow, Pi.sub_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul, cond_true, cond_false]; ring)
    (j := j) (by simp [Ch.pow, hj])
  have hu : v ((d j).f 0 ^ (2 * M)) = 1 := by simp [hj]
  have e0 := fun k => eG j k 0
  generalize (d j).f 0 ^ (2 * M) = u at h1 hu e0
  obtain ⟨n, hn⟩ := exists_add_of_le hM.le
  have h2 := key D.zero_mem
    (fun b => bif b then fun k i x z => if k = i then u * (d i).f (z + x) ^ n * (d i).f (z - x) ^ M else 0 else G j)
    (Bool.forall_bool.2 ⟨hG j, fun k i => by
      by_cases e : k = i <;> simp only [cond_true, e, if_true, if_false]
      · exact mem_pair (in_cast (in_smul hu.le (in_pow (d i).mem n)) (by rw [dH, hn]; module))
          (in_cast (in_pow (d i).mem M) (by rw [dH]))
      · exact W.zero_mem⟩) (fun _ => u) (fun _ => hu.le) (Bool.forall_bool.2 ⟨e0, fun k z => by simp [hn]; ring⟩)
  obtain ⟨c₁, s₁, e₁⟩ := h1
  obtain ⟨c₂, s₂, e₂⟩ := h2
  refine ⟨fun s => (u ^ (2 * r + 2))⁻¹ • (u ^ (r + 1) • c₁ s + κ • c₂ s), fun s hs =>
    sec_smul (by simp [hu]) (add_mem (sec_smul (by simp [hu]) (s₁ s hs)) (sec_smul hκ (s₂ s hs))), fun s hs z hz => ?_⟩
  have e₁ := e₁ ⟨s, hs⟩ z hz; have e₂ := e₂ ⟨s, hs⟩ z hz
  simp only [cond_true, cond_false, Pi.smul_apply, smul_eq_mul] at e₁ e₂
  generalize ω (G j) s 0 z = w at e₁ e₂
  simp only [ω, add_zero, sub_zero, lin_diag, List.prod_map_mul, prod_pow, List.map_const', List.prod_replicate, hs] at e₂
  simp only [Pi.sub_apply, cob_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, cob_mul, cob_add]
  rw [sub_eq_zero, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ (v_ne hu))]
  apply mul_left_cancel₀ (pow_ne_zero (2 * M) hz)
  rw [hn] at e₁ e₂ ⊢
  linear_combination u ^ (r + 1) * e₁ + κ * e₂

theorem killed (good : Good v D L) (t : Triv y L') (good' : Good v D L') {κ : ℂ} (hκ : v κ ≤ 1) (far : Far v D y κ)
    {d : I → Ch v D L} {u : Finset I} (hd : Covers v D fun i : u => (d i).f) : Killed κ y d := by
  obtain ⟨i, -⟩ := hd.gen 0
  obtain ⟨I', _, b, hb, hc⟩ := good.exists_cover (d i).pol
  have hH := (d i).pol.nsmul two_ne_zero
  let d' (j) : Ch v D L := ⟨_, _, hH.nsmul four_ne_zero, in_two (hb j)⟩
  have hd' : Covers v D fun j => (d' j).f := ⟨fun z => hc.gen _, fun x hx => hc.tube _ (add_mem hx hx)⟩
  exact (killed_std good t good' hκ far hH hb (fun _ => rfl) (fun _ _ => rfl) hd').any hκ good hd' hd

end ArtinSoluble.Z.K.CechAcyclicity
