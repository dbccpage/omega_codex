import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Chebotarev
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.CocycleAlgebra.Values
noncomputable section
namespace ArtinSoluble.D
open Filter Lines Matrix Module IsLocalRing Polar
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {g : 𝔾 p} {ν R κ : Type} [Fintype ν] [DecidableEq ν] [CommRing R] [Field κ]

def fq (K : LimitField p) (ℓ : ν → R) (q : Marked p) : (K.toSubgroup → ν → R) →ₗ[R] R :=
  comp ℓ ∘ₗ LinearMap.proj (inK K.toSubgroup q.φ)

theorem fq_eq_dotProduct (ℓ : ν → R) (q : Marked p) (a : K.toSubgroup → ν → R) : fq K ℓ q a = ℓ ⬝ᵥ a (inK K.toSubgroup q.φ) := rfl

structure IsClasses (ρ : MatRep K.toSubgroup ν κ) (A : Submodule κ (K.toSubgroup → ν → κ)) (k : ℕ) : Prop where
  le : A ≤ Z1 ρ κ
  steady : ∀ a ∈ A, Steady a
  disj : ∀ a ∈ A, a ∈ LinearMap.range (cobd ρ.lin) → a = 0
  finite : FiniteDimensional κ A
  rank : finrank κ A = k

variable (ρ ρ' : MatRep K.toSubgroup ν R) (L : Set (Marked p)) (ℓ e : ν → R) (D : Finset (Marked p) → R)

def Corank [IsLocalRing R] (J : Finset (Marked p)) (k : ℕ) : Prop :=
  ∃ A B, IsClasses (ρ.map (residue R)) A k ∧ IsClasses (ρ'.map (residue R)) B k ∧ ∃ X ∈ fresh p,
    ∀ Q : Finset (Marked p), (∀ q ∈ Q, q ∈ X ∩ L) → Distinct K Q → Q.card = k →
      (∀ a ∈ A, (∀ q ∈ Q, fq K (residue R ∘ ℓ) q a = 0) → a = 0) →
      (∀ b ∈ B, (∀ q ∈ Q, fq K (residue R ∘ e) q b = 0) → b = 0) → IsUnit (D (J ∪ Q))

def Adjugate (J : Finset (Marked p)) : Prop :=
  (∃ᶠ q in fresh p, q ∈ L ∧ IsUnit (D (insert q J))) →
    ∃ a ∈ Z1 ρ R, ∃ b ∈ Z1 ρ' R, Steady a ∧ Steady b ∧
      ∀ᶠ w in fresh p, w ∈ L → D J ∣ D (insert w J) - fq K ℓ w a * fq K e w b

structure TwistSetting (c : IsConj K g) (Φ : Frame K.toSubgroup) (ζ ζ' : R) : Prop where
  θ : Φ.θ = c.θ
  eps : ∀ h ∈ Φ.H, eps p h = 1
  scalar : Φ.Scalar ρ ζ ζ'
  scalar' : Φ.Scalar ρ' ζ' ζ
  infinite : ∀ n, 0 < n → IsUnit (ζ ^ n - 1)
  one : ℓ ⬝ᵥ e = 1
  fix : ℓ ᵥ* ρ c.φ = ℓ
  fix' : e ᵥ* ρ' c.φ = e
  lines : ∀ h ∈ Φ.H, L ∈ near K (h * c.φ : K.toSubgroup)

variable {ρ ρ' L ℓ e D} {c : IsConj K g} {Φ : Frame K.toSubgroup} {ζ ζ' : R} {J : Finset (Marked p)} {k : ℕ}

theorem IsClasses.cut {ρ : MatRep K.toSubgroup ν κ} {A} {Q : Finset (Marked p)} (h : IsClasses ρ A (k + Q.card)) {ℓ : ν → κ}
    (hs : ∀ v : Q → κ, ∃ a ∈ A, ∀ q : Q, fq K ℓ q a = v q) :
    ∃ A', IsClasses ρ A' k ∧ ∀ a ∈ A, (∀ q ∈ Q, fq K ℓ q a = 0) → a ∈ A' := by
  have := h.finite
  let f : A →ₗ[κ] Q → κ := LinearMap.pi fun q => fq K ℓ q ∘ₗ A.subtype
  have le := Submodule.map_subtype_le A (LinearMap.ker f)
  refine ⟨_, ⟨le.trans h.le, fun a ha => h.steady a (le ha), fun a ha => h.disj a (le ha), inferInstance, ?_⟩,
    fun a ha h0 => ⟨⟨a, ha⟩, funext fun q => h0 q q.2, rfl⟩⟩
  have := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 fun v => (hs v).elim fun a ha => ⟨⟨a, ha.1⟩, funext ha.2⟩, h.rank] at this
  rw [Submodule.finrank_map_subtype_eq]
  simp at this; omega

theorem Corank.cut [IsLocalRing R] {m : ℕ} (h : Corank ρ ρ' L ℓ e D J (k + m)) :
    ∃ A B, IsClasses (ρ.map (residue R)) A (k + m) ∧ IsClasses (ρ'.map (residue R)) B (k + m) ∧ ∃ X ∈ fresh p,
      ∀ Q : Finset (Marked p), (∀ q ∈ Q, q ∈ X ∩ L) → Distinct K Q → Q.card = m →
      (∀ v : Q → _, ∃ a ∈ A, ∀ q : Q, fq K (residue R ∘ ℓ) q a = v q) →
      (∀ v : Q → _, ∃ a ∈ B, ∀ q : Q, fq K (residue R ∘ e) q a = v q) → Corank ρ ρ' L ℓ e D (J ∪ Q) k := by
  obtain ⟨A, B, hA, hB, X, hX, h⟩ := h
  refine ⟨A, B, hA, hB, X, hX, ?_⟩
  rintro Q hQ hd rfl sA sB
  obtain ⟨A', hA', mA⟩ := hA.cut sA
  obtain ⟨B', hB', mB⟩ := hB.cut sB
  refine ⟨A', B', hA', hB', _, inter_mem hX (fresh_ne Q), fun P hP dP cP iA iB => ?_⟩
  rw [Finset.union_assoc]
  refine h _ (Finset.forall_mem_union.2 ⟨hQ, fun q hq => ⟨(hP q hq).1.1, (hP q hq).2⟩⟩)
    (hd.union dP fun q hq => (hP q hq).1.2) ?_ (fun a ha h0 => ?_) fun a ha h0 => ?_
  · rw [Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun q h k => (hP q k).1.2 q h rfl)]; omega
  · exact iA a (mA a ha (Finset.forall_mem_union.1 h0).1) (Finset.forall_mem_union.1 h0).2
  · exact iB a (mB a ha (Finset.forall_mem_union.1 h0).1) (Finset.forall_mem_union.1 h0).2

theorem Corank.isUnit [IsLocalRing R] (h : Corank ρ ρ' L ℓ e D J 0) : IsUnit (D J) := by
  obtain ⟨A, B, hA, hB, X, -, h⟩ := h
  have := hA.finite; have := hB.finite
  simpa using h ∅ (by simp) (by simp [Distinct]) rfl (by simp [Submodule.finrank_eq_zero.1 hA.rank])
    (by simp [Submodule.finrank_eq_zero.1 hB.rank])

theorem IsClasses.exists_poly_eventually_fq_surjective {ρ : MatRep K.toSubgroup ν κ} {A} (h : IsClasses ρ A (k + 1)) {z z' : κ}
    (s : Φ.Scalar ρ z z') {ℓ e : ν → κ} (hℓ : ℓ ⬝ᵥ e = 1) (φ : K.toSubgroup) :
    ∃ P ∈ Poly Φ.H Φ.σ z, (∃ x ∈ Φ.H, P x ≠ 0) ∧ ∀ x ∈ Φ.H, P x ≠ 0 → ∀ᶠ w in near K (x * Φ.θ x * φ : K.toSubgroup),
      ∀ v : ({w} : Finset _) → κ, ∃ a ∈ A, ∀ q, fq K ℓ q.1 a = v q := by
  obtain ⟨a, ha, h0⟩ := A.exists_mem_ne_zero_of_ne_bot (by rintro rfl; simpa using h.rank)
  obtain ⟨x, hx, hne⟩ := s.exists_dotProduct_cocycle_ne_zero (h.le ha) hℓ (mt (h.disj a ha) h0) φ
  refine ⟨_, s.cocycle_sum_mem_poly (h.le ha) ℓ φ, ⟨x, hx, by rwa [s.dotProduct_cocycle_mul_eq_add (h.le ha) ℓ φ hx] at hne⟩, fun x hx hne => ?_⟩
  filter_upwards [(h.steady a ha).near (x * Φ.θ x * φ)] with w hw v
  have : fq K ℓ w a ≠ 0 := by rwa [fq_eq_dotProduct, hw, s.dotProduct_cocycle_mul_eq_add (h.le ha) ℓ φ hx]
  refine ⟨(v ⟨w, by simp⟩ / fq K ℓ w a) • a, A.smul_mem _ ha, fun ⟨q, hq⟩ => ?_⟩
  obtain rfl := Finset.mem_singleton.1 hq
  simp [this]

theorem IsConj.tendsto (c : IsConj K g) (x : K.toSubgroup) :
    Tendsto (bar g) (near K (x * c.φ : K.toSubgroup)) (near K (c.θ x * c.φ : K.toSubgroup)) := by
  convert tendsto_bar c.conj c.eps _ using 2
  simp [mul_assoc]

theorem IsClasses.general_pair {ρ : MatRep K.toSubgroup ν κ} {A} (h : IsClasses ρ A (k + 2)) {z z' : κ}
    (s : Φ.Scalar ρ z z') {ℓ e : ν → κ} (hℓ : ℓ ⬝ᵥ e = 1) (hθ : Φ.θ = c.θ) :
    ∃ P ∈ Poly Φ.H Φ.σ z, (∃ x ∈ Φ.H, P x ≠ 0) ∧ ∀ x ∈ Φ.H, P x ≠ 0 → ∀ᶠ w in near K (x * c.φ : K.toSubgroup),
      ∀ v : ({w, bar g w} : Finset _) → κ, ∃ a ∈ A, ∀ q, fq K ℓ q.1 a = v q := by
  obtain ⟨a, ha⟩ := exists_linearIndependent_of_le_finrank (R := κ) (M := A) (n := 2) (by rw [h.rank]; omega)
  have m := fun i => h.le (a i).2
  obtain rfl := inv_eq_of_mul_eq_one_right s.mul
  refine ⟨_, sub_mem (mul_mem (s.eig (m 0) ℓ c.φ).mem_poly (s.eig_bar (m 1) ℓ c.φ).mem_poly')
    (mul_mem (s.eig (m 1) ℓ c.φ).mem_poly (s.eig_bar (m 0) ℓ c.φ).mem_poly'),
    s.exists_pair (m 0) (m 1) hℓ (fun x y hxy => ?_) c.φ, fun x _ hne => ?_⟩
  · simpa using Fintype.linearIndependent_iff.1 ha ![x, y]
      (Subtype.ext (by simpa using h.disj _ (x • a 0 + y • a 1).2 hxy))
  have st := fun x => eventually_all.2 fun i => (h.steady _ (a i).2).near x
  filter_upwards [st (x * c.φ), (c.tendsto x).eventually (st (c.θ x * c.φ))] with w h1 h2 v
  simp only [Pi.sub_apply, Pi.mul_apply, hθ, ← h1, ← h2, ← fq_eq_dotProduct] at hne
  refine ⟨(fq K ℓ w (a 0) * fq K ℓ (bar g w) (a 1) - fq K ℓ w (a 1) * fq K ℓ (bar g w) (a 0))⁻¹ •
    ((v ⟨w, by simp⟩ * fq K ℓ (bar g w) (a 1) - v ⟨bar g w, by simp⟩ * fq K ℓ w (a 1)) • (a 0).1 +
    (v ⟨bar g w, by simp⟩ * fq K ℓ w (a 0) - v ⟨w, by simp⟩ * fq K ℓ (bar g w) (a 0)) • (a 1).1),
    A.smul_mem _ (add_mem (A.smul_mem _ (a 0).2) (A.smul_mem _ (a 1).2)), fun ⟨q, hq⟩ => ?_⟩
  simp only [map_smul, map_add, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hne]
  obtain rfl | rfl : q = w ∨ q = bar g w := by simpa using hq
  all_goals ring

namespace TwistSetting
variable (t : TwistSetting ρ ρ' L ℓ e c Φ ζ ζ')
include t

theorem both [IsLocalRing R] {P Q} (hP : P ∈ Poly Φ.H Φ.σ (residue R ζ)) (hQ : Q ∈ Poly Φ.H Φ.σ (residue R ζ'))
    (h1 : ∃ a ∈ Φ.H, P a ≠ 0) (h2 : ∃ a ∈ Φ.H, Q a ≠ 0) : ∃ a ∈ Φ.H, P a ≠ 0 ∧ Q a ≠ 0 := by
  have m := (t.scalar.map (residue R)).mul
  simp only [← mul_ne_zero_iff]
  refine exists_mul_ne_zero (left_ne_zero_of_mul_eq_one m) (fun h => ?_) hP ?_ h1 h2
  · obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    simpa [h] using (t.infinite n hn).map (residue R)
  · simpa only [← inv_eq_of_mul_eq_one_right m, Polar.Poly, inv_inv, or_comm] using hQ

theorem map_one {R' : Type} [CommRing R'] (f : R →+* R') : (f ∘ ℓ) ⬝ᵥ (f ∘ e) = 1 := by
  rw [← RingHom.map_dotProduct, t.one, _root_.map_one]

variable [IsLocalRing R]

theorem exists_eventually_corank_insert (h : Corank ρ ρ' L ℓ e D J (k + 1)) :
    ∃ x ∈ Φ.H, ∀ᶠ q in near K (x * Φ.θ x * c.φ : K.toSubgroup), Corank ρ ρ' L ℓ e D (insert q J) k := by
  obtain ⟨A, B, hA, hB, X, hX, h⟩ := h.cut
  obtain ⟨P, hP, nP, gP⟩ := hA.exists_poly_eventually_fq_surjective (t.scalar.map _) (t.map_one (residue R)) c.φ
  obtain ⟨Q, hQ, nQ, gQ⟩ := hB.exists_poly_eventually_fq_surjective (t.scalar'.map _) ((dotProduct_comm _ _).trans (t.map_one (residue R))) c.φ
  obtain ⟨x, hx, h1, h2⟩ := t.both hP hQ nP nQ
  refine ⟨x, hx, ?_⟩
  filter_upwards [gP x hx h1, gQ x hx h2, near_le_fresh hX, t.lines _ (mul_mem hx (Φ.θ_mem x hx))] with q a b hX hL
  simpa using h {q} (by simp [hX, hL]) (.singleton q) rfl a b

theorem corank_pair (h : Corank ρ ρ' L ℓ e D J (k + 2)) :
    ∃ x ∈ Φ.H, ∀ᶠ z in near K (x * c.φ : K.toSubgroup), z.w.D ≤ K.toSubgroup → Corank ρ ρ' L ℓ e D (J ∪ {z, bar g z}) k := by
  obtain ⟨A, B, hA, hB, X, hX, h⟩ := h.cut
  obtain ⟨P, hP, nP, gP⟩ := hA.general_pair (t.scalar.map _) (t.map_one (residue R)) t.θ
  obtain ⟨Q, hQ, nQ, gQ⟩ := hB.general_pair (t.scalar'.map _) ((dotProduct_comm _ _).trans (t.map_one (residue R))) t.θ
  obtain ⟨x, hx, h1, h2⟩ := t.both hP hQ nP nQ
  refine ⟨x, hx, ?_⟩
  filter_upwards [gP x hx h1, gQ x hx h2, inter_mem (near_le_fresh hX) (t.lines _ hx),
    c.tendsto x (inter_mem (near_le_fresh hX) (t.lines _ (t.θ ▸ Φ.θ_mem x hx)))] with q a b h1 h2 hD
  exact h _ (by simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]; exact ⟨h1, h2⟩) (.pair c.not_mem hD) (Finset.card_pair (ne_bar c.not_mem hD)) a b

theorem exists_unit (h : Corank ρ ρ' L ℓ e D J k) (N : ℕ → Finset (Marked p) → Prop) (h0 : N 0 J)
    (hN : ∀ j J, N j J → ∀ x ∈ Φ.H, ∃ᶠ q in near K (x * Φ.θ x * c.φ : K.toSubgroup), N (j + 1) (insert q J)) :
    ∃ J', N k J' ∧ IsUnit (D J') := by
  induction k generalizing J N with
  | zero => exact ⟨J, h0, h.isUnit⟩
  | succ k ih =>
    obtain ⟨x, hx, h⟩ := t.exists_eventually_corank_insert h
    obtain ⟨q, h1, h2⟩ := ((hN 0 J h0 x hx).and_eventually h).exists
    exact ih h2 (fun j => N (j + 1)) h1 fun j => hN (j + 1)

theorem exists_small (h : Corank ρ ρ' L ℓ e D J k) (N : Finset (Marked p) → Prop) (h0 : N J)
    (hN : ∀ J, N J → ∀ x ∈ Φ.H, ∀ᶠ z in near K (x * c.φ : K.toSubgroup), z.w.D ≤ K.toSubgroup → N (J ∪ {z, bar g z})) :
    ∃ J', N J' ∧ Corank ρ ρ' L ℓ e D J' (k % 2) := by
  induction k using Nat.twoStepInduction generalizing J with
  | zero => exact ⟨J, h0, h⟩
  | one => exact ⟨J, h0, h⟩
  | more k ih _ =>
    obtain ⟨x, hx, h⟩ := t.corank_pair h
    obtain ⟨q, hD, h1, h2⟩ := ((frequently_split (x * c.φ).2 (by simp [t.eps x hx, c.eps])).and_eventually
      ((hN J h0 x hx).and h)).exists
    simpa using ih (h2 hD) (h1 hD)

theorem mem_of_corank_one (h : Corank ρ ρ' L ℓ e D J 1) (hA : Adjugate ρ ρ' L ℓ e D J) {δ : R}
    (hδ : (δ • 1, 0) ∈ Submodule.span R (Set.range fun g => (ρ g, ρ' (Φ.θ g)))) {I : Ideal R} (hJ : D J ∈ I)
    (hI : ∀ x ∈ Φ.H, ∀ᶠ z in near K (x * c.φ : K.toSubgroup), z.w.D ≤ K.toSubgroup → D (insert z J) - D (insert (bar g z) J) ∈ I) :
    δ ∈ I := by
  obtain ⟨x, hx, h⟩ := t.exists_eventually_corank_insert h
  have hy := mul_mem hx (Φ.θ_mem x hx)
  generalize x * Φ.θ x = y at h hy
  have fr := fun x (hx : x ∈ Φ.H) => frequently_split (K := K) (x * c.φ).2 (by simp [t.eps x hx, c.eps])
  obtain ⟨a, ha, b, hb, sa, sb, hab⟩ := hA ((((fr y hy).and_eventually (h.and (t.lines y hy))).mono
    fun q k => ⟨k.2.2, k.2.1.isUnit⟩).filter_mono near_le_fresh)
  let π := Ideal.Quotient.mk I
  have val : ∀ x ∈ Φ.H, ∀ᶠ w in near K (x * c.φ : K.toSubgroup),
      π (D (insert w J)) = (π ∘ ℓ) ⬝ᵥ (π ∘ a (x * c.φ)) * (π ∘ e) ⬝ᵥ (π ∘ b (x * c.φ)) := fun x hx => by
    filter_upwards [near_le_fresh hab, t.lines x hx, sa.near (x * c.φ), sb.near (x * c.φ)] with w h1 h2 h3 h4
    rw [← RingHom.map_dotProduct, ← RingHom.map_dotProduct, ← map_mul, ← h3, ← h4]
    exact Ideal.Quotient.eq.2 (I.mem_of_dvd (h1 h2) hJ)
  have z : ∀ {ρ : MatRep K.toSubgroup ν R} {a}, a ∈ Z1 ρ R → (fun g => π ∘ a g) ∈ Z1 (ρ.map π) (R ⧸ I) :=
    fun h x y => by ext i; simp [h x y, RingHom.map_mulVec]
  have fix : ∀ {ρ : MatRep K.toSubgroup ν R} {ℓ}, ρ y = 1 → ℓ ᵥ* ρ c.φ = ℓ → (π ∘ ℓ) ᵥ* ρ.map π (y * c.φ) = π ∘ ℓ :=
    fun h k => by ext i; rw [MatRep.map_apply, ← RingHom.map_vecMul, _root_.map_mul, h, one_mul, k]; rfl
  have sp : ∀ T ∈ Submodule.span R (Set.range fun g => (ρ g, ρ' (Φ.θ g))),
      (T.1.map π, T.2.map π) ∈ Submodule.span (R ⧸ I) (Set.range fun g => (ρ.map π g, ρ'.map π (Φ.θ g))) := by
    intro T hT
    let f : Matrix ν ν R →ₗ[R] Matrix ν ν (R ⧸ I) := (Algebra.linearMap R (R ⧸ I)).mapMatrix
    have := Submodule.apply_mem_span_image_of_mem_span (f.prodMap f) hT
    rw [← Set.range_comp] at this
    exact Submodule.span_subset_span R _ _ this
  have := (t.scalar.map π).mul_eq_zero_of_symm (t.scalar'.map π) (t.map_one π) (δ := π δ)
    (by simpa [smul_one_eq_diagonal] using sp _ hδ) (ι := Unit) (fun _ => z ha) (fun _ => z hb) (φ := c.φ)
    (fun x hx => ?_) (fix (t.scalar.triv y hy) t.fix) (fix (t.scalar'.triv y hy) t.fix')
  · obtain ⟨q, -, h1, h2⟩ := ((fr y hy).and_eventually (h.and (val y hy))).exists
    rw [Fintype.sum_unique, ← h2] at this
    exact Ideal.Quotient.eq_zero_iff_mem.1 ((h1.isUnit.map π).mul_left_eq_zero.1 this)
  · obtain ⟨q, hD, h1, h2, h3⟩ := ((fr x hx).and_eventually ((hI x hx).and ((val x hx).and
      ((c.tendsto x).eventually (val _ (t.θ ▸ Φ.θ_mem x hx)))))).exists
    rw [Fintype.sum_unique, Fintype.sum_unique, t.θ, ← h2, ← h3]
    exact Ideal.Quotient.eq.2 (h1 hD)

end TwistSetting
end ArtinSoluble.D
