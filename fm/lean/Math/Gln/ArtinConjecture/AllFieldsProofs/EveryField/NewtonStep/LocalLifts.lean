import Gln.ArtinConjecture.AllFields.GaloisPoints.FramedLifting.UnramifiedCochains
import Gln.ArtinConjecture.AllFields.GaloisPoints.TriangularAlgebra
import Gln.ArtinConjecture.AllFields.GaloisPoints.FramedLifting.Newton
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonStep.Division
set_option maxSynthPendingDepth 3
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.NewtonStepAlgebra
open ArtinSoluble DiscreteCohomology Dual R.ModelComparison₂ ArtinAllFields ArtinAllFields.Gal ArtinAllFields.Gal.Framed
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {v : F.Prime}

theorem ext_deep {M : Type} [Monoid M] (hd : Deep v) {f₁ f₂ : F.G → M} (h₁ : f₁ 1 = 1) (h₂ : f₂ 1 = 1)
    (m₁ : ∀ a b : F.G, ↑a ∈ v.place.D → ↑b ∈ v.place.D → f₁ (a * b) = f₁ a * f₁ b)
    (m₂ : ∀ a b : F.G, ↑a ∈ v.place.D → ↑b ∈ v.place.D → f₂ (a * b) = f₂ a * f₂ b)
    (s₁ : SmoothOn v.place.D f₁) (s₂ : SmoothOn v.place.D f₂) (hτ : f₁ (tau v) = f₂ (tau v))
    (hφ : f₁ (frob v) = f₂ (frob v)) (g : F.G) (hg : (g : 𝔾 p) ∈ v.place.D) : f₁ g = f₂ g := by
  let H : Subgroup F.G :=
    { carrier := {g | (g : 𝔾 p) ∈ v.place.D ∧ f₁ g = f₂ g}
      one_mem' := ⟨v.place.D.one_mem, h₁.trans h₂.symm⟩
      mul_mem' := fun {a b} ha hb => ⟨v.place.D.mul_mem ha.1 hb.1, by rw [m₁ _ _ ha.1 hb.1, m₂ _ _ ha.1 hb.1, ha.2, hb.2]⟩
      inv_mem' := fun {g} hg => ⟨v.place.D.inv_mem hg.1, by
        have e₁ := m₁ g⁻¹ g (v.place.D.inv_mem hg.1) hg.1
        have e₂ := m₂ g g⁻¹ hg.1 (v.place.D.inv_mem hg.1)
        rw [inv_mul_cancel, h₁] at e₁; rw [mul_inv_cancel, h₂] at e₂
        calc f₁ g⁻¹ = f₁ g⁻¹ * (f₂ g * f₂ g⁻¹) := by rw [← e₂, mul_one]
          _ = f₁ g⁻¹ * f₁ g * f₂ g⁻¹ := by rw [← mul_assoc, hg.2]
          _ = f₂ g⁻¹ := by rw [← e₁, one_mul]⟩ }
  have mem := hd.marked.toIsOver.D_le (H.map F.G.subtype).isClosed_topologicalClosure
    (subset_closure ⟨tau v, ⟨v.place.I_le_D (tau_mem_I hd), hτ⟩, rfl⟩) (subset_closure ⟨frob v, ⟨frob_mem v, hφ⟩, rfl⟩) ⟨hg, g.2⟩
  obtain ⟨U₁, hU₁⟩ := s₁
  obtain ⟨U₂, hU₂⟩ := s₂
  obtain ⟨_, hx, x, hH, rfl⟩ := mem_closure_iff.1 mem {x | (g : 𝔾 p)⁻¹ * x ∈ U₁ ∧ (g : 𝔾 p)⁻¹ * x ∈ U₂}
    ((U₁.isOpen.preimage (continuous_const.mul continuous_id)).inter (U₂.isOpen.preimage (continuous_const.mul continuous_id)))
    (by simp [one_mem])
  have hD := v.place.D.mul_mem (v.place.D.inv_mem hg) hH.1
  rw [← hU₁ g (g⁻¹ * x) hg hD hx.1, ← hU₂ g (g⁻¹ * x) hg hD hx.2, mul_inv_cancel_left, hH.2]

theorem exists_hom_fin {A : Type} [CommGroup A] [Finite A] (hd : Deep v) {k : ℕ} (hk : ∀ a : A, a ^ p ^ k = 1) (t f : A) :
    ∃ c : F.G → A, SmoothOn v.place.D c ∧ (∀ a b : F.G, ↑a ∈ v.place.D → ↑b ∈ v.place.D → c (a * b) = c a * c b) ∧
      c (tau v) = t ∧ c (frob v) = f := by
  let ρ : Representation ℤ F.G (Additive A) := 1
  have hu : TrivialOn ρ v.place.I := fun _ _ _ => rfl
  have hρ : DiscreteCohomology.IsFin p ρ := ⟨inferInstance, fun m => ⟨⟨⟨⊤, isOpen_univ⟩, Subgroup.Normal.mk fun _ _ _ => trivial⟩, fun _ _ => rfl⟩, k, fun m => hk m.toMul⟩
  have hq := hd.marked
  obtain ⟨n, hn⟩ := hρ.torsion
  obtain ⟨ρ', hB⟩ := exists_dual hρ hn
  have := hρ.finite
  have := hB.right.finite
  have hw : v.place ∉ pPlaces p := hq.moving.not_mem_pPlaces
  obtain ⟨φ₀, hf, e⟩ := exists_injective_singularFinite (τ := tau v) hq rfl hu
  obtain ⟨φ', hf', -⟩ := exists_injective_singularFinite (τ := tau v) hq rfl (dual_unram hB hw hu)
  have a := Nat.card_le_card_of_injective φ' hf'
  rw [card_loc_top hB.flip, pDeg, if_neg hw, Nat.card_prod, add_zero, pow_one, mul_comm] at a
  have b := hf.bijective_of_nat_card_le (by
    rw [card_loc_top hB, pDeg, if_neg hw, Nat.card_prod, add_zero, pow_one, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_of_mul_le_mul_right a Nat.card_pos))
  have z : Nat.card (Z0 ρ v.place.D) = Nat.card (Additive A) :=
    Nat.card_congr (Equiv.subtypeUnivEquiv fun _ _ _ => rfl)
  let ev : Loc ρ v.place ⊤ → Additive A × Additive A := fun c => (c.1 (tau v), c.1 (frob v))
  have evi : Function.Injective ev := fun c c' h => by
    refine Subtype.ext (funext fun g => ?_)
    by_cases hg : (g : 𝔾 p) ∈ v.place.D
    · exact sub_eq_zero.1 (cocycle_eq_zero_of_tau_of_frobenius (q := ⟨v.place, tau v, frob v⟩) hq.toIsOver rfl rfl (c - c').2.1.1
        (sub_eq_zero.2 (congrArg (·.1) h)) (sub_eq_zero.2 (congrArg (·.2) h)) g hg)
    · rw [c.2.1.2 g hg, c'.2.1.2 g hg]
  obtain ⟨c, hc⟩ := (evi.bijective_of_nat_card_le (by rw [Nat.card_eq_of_bijective _ b, Nat.card_prod, Nat.card_prod, z])).2
    (Additive.ofMul t, Additive.ofMul f)
  exact ⟨fun g => (c.1 g).toMul, c.2.1.1.1.comp₂ c.2.1.1.1 fun x _ => x.toMul,
    fun a b ha hb => congrArg Additive.toMul (c.2.1.1.2 a b ha hb), congrArg (·.1.toMul) hc, congrArg (·.2.toMul) hc⟩

variable {n : ℕ} {R : Type} [CommRing R] [CA.IsCNL R]

omit [CA.IsCNL R] in
theorem mul_mem {I J : Ideal R} {x y : Mat n R} (hx : ∀ i l, x i l ∈ I) (hy : ∀ i l, y i l ∈ J) (i l) : (x * y) i l ∈ I * J := by
  rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun a _ => Ideal.mul_mem_mul (hx i a) (hy a l)

theorem pow_sub_one_mem (hp : (p : R) ∈ IsLocalRing.maximalIdeal R) {y : Mat n R} (hy : ∀ i l, (y - 1) i l ∈ IsLocalRing.maximalIdeal R)
    (j : ℕ) : ∀ i l, (y ^ p ^ j - 1) i l ∈ IsLocalRing.maximalIdeal R ^ (j + 1) := by
  induction j with
  | zero => simpa using hy
  | succ j ih =>
    set x := y ^ p ^ j - 1 with hx
    obtain ⟨r, hr⟩ : ∃ r, ((x + 1) ^ p : Mat n R) = x ^ p + 1 ^ p + (p : Mat n R) * x * r :=
      ⟨_, by rw [(Commute.one_right x).add_pow_prime_eq Fact.out]; ring_nf; simp [mul_assoc]; rfl⟩
    intro i l
    rw [pow_succ p, pow_mul, show y ^ p ^ j = x + 1 by simp [hx], hr, one_pow,
      show x ^ p + 1 + (p : Mat n R) * x * r - 1 = x ^ p + (p : Mat n R) * x * r by abel, Matrix.add_apply]
    refine add_mem ?_ ?_
    · obtain ⟨q, hq⟩ : ∃ q, p = 2 + q := ⟨p - 2, by have := (Fact.out : p.Prime).two_le; omega⟩
      rw [hq, show x ^ (2 + q) = x * x * x ^ q by rw [pow_add, sq]]
      have := mul_mem (mul_mem ih ih) (J := ⊤) (y := x ^ q) (fun _ _ => trivial) i l
      rw [Ideal.mul_top, ← pow_add] at this
      exact Ideal.pow_le_pow_right (by omega) this
    · rw [← nsmul_eq_mul, smul_mul_assoc, Matrix.smul_apply, nsmul_eq_mul, pow_succ']
      have := mul_mem ih (J := ⊤) (y := r) (fun _ _ => trivial) i l
      rw [Ideal.mul_top] at this
      exact Ideal.mul_mem_mul hp this

variable [Finite (IsLocalRing.ResidueField R)]

theorem exists_lift (hd : Deep v) (hp : (p : R) ∈ IsLocalRing.maximalIdeal R) {T Φ : Mat n R}
    (hT : ∀ i l, (T - 1) i l ∈ IsLocalRing.maximalIdeal R) (hΦ : ∀ i l, (Φ - 1) i l ∈ IsLocalRing.maximalIdeal R) (comm : Commute T Φ) :
    ∃ c : F.G → Mat n R, c 1 = 1 ∧ c (tau v) = T ∧ c (frob v) = Φ ∧
      (∀ a b : F.G, ↑a ∈ v.place.D → ↑b ∈ v.place.D → c (a * b) = c a * c b) ∧
      ∀ k : ℕ, SmoothOn v.place.D fun g => (c g).map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ k)) := by
  let m := IsLocalRing.maximalIdeal R
  let π : ∀ k : ℕ, Mat n R →+* Mat n (R ⧸ m ^ k) := fun k => (Ideal.Quotient.mk (m ^ k)).mapMatrix
  have : Finite (R ⧸ m) := ‹Finite (IsLocalRing.ResidueField R)›
  have fin : ∀ k, Finite (R ⧸ m ^ k) := fun k => Ideal.finite_quotient_pow (IsNoetherian.noetherian _) k
  have unit : ∀ k (y : Mat n R), (∀ i l, (y - 1) i l ∈ m) → π k y ^ p ^ k = 1 := fun k y hy => by
    rw [← map_pow, ← sub_eq_zero, ← map_one (π k), ← map_sub]
    exact Matrix.ext fun i l => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_le_pow_right k.le_succ (pow_sub_one_mem hp hy k i l))
  have pos : ∀ k, p ^ k ≠ 0 := fun k => pow_ne_zero _ (NeZero.ne p)
  have ex : ∀ k, ∃ c : F.G → Mat n (R ⧸ m ^ k), SmoothOn v.place.D c ∧
      (∀ a b : F.G, ↑a ∈ v.place.D → ↑b ∈ v.place.D → c (a * b) = c a * c b) ∧ c (tau v) = π k T ∧ c (frob v) = π k Φ ∧ c 1 = 1 := by
    intro k
    have := fin k
    let Tu := Units.ofPowEqOne (π k T) _ (unit k T hT) (pos k)
    let Φu := Units.ofPowEqOne (π k Φ) _ (unit k Φ hΦ) (pos k)
    have cm : Commute Tu Φu := Units.ext (comm.map (π k))
    let A := Subgroup.closure ({Tu, Φu} : Set (Mat n (R ⧸ m ^ k))ˣ)
    let _ : CommGroup A := Subgroup.closureCommGroupOfComm (by
      rintro a (rfl | rfl) b (rfl | rfl) _
      exacts [rfl, cm, cm.symm, rfl])
    have exp : ∀ a : A, a ^ p ^ k = 1 := fun a => Subgroup.closure_induction (p := fun x h => (⟨x, h⟩ : A) ^ p ^ k = 1)
      (by rintro x (rfl | rfl) <;> exact Subtype.ext (Units.ext (unit k _ (by assumption))))
      (one_pow _) (fun x y _ _ hx hy => (mul_pow (⟨x, _⟩ : A) ⟨y, _⟩ _).trans (by rw [hx, hy, one_mul]))
      (fun x _ hx => (inv_pow (⟨x, _⟩ : A) _).trans (by rw [hx, inv_one])) a.2
    obtain ⟨c, s, mul, h1, h2⟩ := exists_hom_fin hd exp (⟨Tu, Subgroup.subset_closure (Or.inl rfl)⟩ : A) ⟨Φu, Subgroup.subset_closure (Or.inr rfl)⟩
    refine ⟨fun g => ((c g).1 : Mat n (R ⧸ m ^ k)), s.comp₂ s fun x _ => (x.1 : Mat n (R ⧸ m ^ k)),
      fun a b ha hb => by simp [mul a b ha hb], by simp [h1]; rfl, by simp [h2]; rfl, ?_⟩
    have := mul 1 1 v.place.D.one_mem v.place.D.one_mem
    rw [mul_one, left_eq_mul] at this
    simp [this]
  choose c sc mc cτ cφ c1 using ex
  let o : ∀ (_ : ℕ), F.G → Mat n R := fun k g => (c k g).map Quotient.out
  have ho : ∀ k g, π k (o k g) = c k g := fun k g => Matrix.ext fun i j => Quotient.out_eq (c k g i j)
  have compat : ∀ {k l : ℕ}, k ≤ l → ∀ g : F.G, ↑g ∈ v.place.D → π k (o l g) = c k g := by
    intro k l le g hg
    let f := Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := m) le)
    have fo : ∀ y, f.mapMatrix (π l y) = π k y := fun y => Matrix.ext fun i j => Ideal.Quotient.factor_mk (Ideal.pow_le_pow_right (I := m) le) (y i j)
    have e := ext_deep hd (f₁ := fun g => f.mapMatrix (c l g)) (f₂ := c k) (by simp [c1]) (c1 k)
      (fun a b ha hb => by simp [mc l a b ha hb]) (mc k) ((sc l).comp₂ (sc l) fun x _ => f.mapMatrix x) (sc k)
      (by simp only [cτ, fo]) (by simp only [cφ, fo]) g hg
    rw [← fo, ← e]
    exact congrArg f.mapMatrix (ho l g)
  have cau : ∀ g : F.G, ↑g ∈ v.place.D → ∀ i j, ∀ {k l}, k ≤ l → o k g i j ≡ o l g i j [SMOD m ^ k • (⊤ : Submodule R R)] :=
    fun g hg i j k l le => SModEq.sub_mem.2 (by
      simpa using Ideal.Quotient.eq.1 (congrFun₂ ((ho k g).trans (compat le g hg).symm) i j))
  choose L hL using fun (g : F.G) (hg : ↑g ∈ v.place.D) i j => IsPrecomplete.prec' (fun k => o k g i j) (cau g hg i j)
  classical
  let lim : F.G → Mat n R := fun g => if hg : ↑g ∈ v.place.D then Matrix.of (L g hg) else 1
  have hlim : ∀ g : F.G, ↑g ∈ v.place.D → ∀ k, π k (lim g) = c k g := fun g hg k => by
    rw [← ho k g]
    refine Matrix.ext fun i j => Ideal.Quotient.eq.2 ?_
    simpa [lim, hg] using SModEq.sub_mem.1 (hL g hg i j k).symm
  have sep : ∀ {a b : Mat n R}, (∀ k, π k a = π k b) → a = b := fun {a b} h => Matrix.ext fun i j =>
    sub_eq_zero.1 ((Submodule.mem_bot R).1 (mem_of_forall (J := ⊥) fun k => by
      simpa using Ideal.Quotient.eq.1 (congrFun₂ (h k) i j)))
  have Dτ := v.place.I_le_D (tau_mem_I hd)
  refine ⟨lim, sep fun k => by rw [hlim 1 v.place.D.one_mem, c1, map_one], sep fun k => by rw [hlim _ Dτ, cτ], sep fun k => by rw [hlim _ (frob_mem v), cφ],
    fun a b ha hb => sep fun k => by rw [hlim _ (v.place.D.mul_mem ha hb), map_mul, hlim _ ha, hlim _ hb, mc k a b ha hb], fun k => ?_⟩
  obtain ⟨U, hU⟩ := sc k
  exact ⟨U, fun a u ha hu hx => ((hlim _ (v.place.D.mul_mem ha hu) k).trans (hU a u ha hu hx)).trans (hlim a ha k).symm⟩

end ArtinAllFieldsProofs.NewtonStepAlgebra
