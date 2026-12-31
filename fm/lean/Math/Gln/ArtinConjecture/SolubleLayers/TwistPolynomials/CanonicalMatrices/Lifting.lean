import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.RigidityStep
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.RankBound.Specialisation
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Gauge.Valuations
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Gauge

namespace ArtinSoluble.G.Can
open Matrix Charts Finset TwistRankBound

set_option linter.unusedSectionVars false
variable {K K' K'' Q H H' ι κ σ : Type} [Field K] [Field K'] [Field K''] [Fintype Q] [DecidableEq Q] [Fintype H]
  [DecidableEq H] [Group H] [Fintype H'] [DecidableEq H'] [Group H'] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem sp_comp (S : Sp K K') (T : Sp K' K'') : ∃ U : Sp K K'', ∀ {x y z}, S.R x y → T.R y z → U.R x z := by
  obtain ⟨U, h⟩ := Sp.of_spec <| (S.spec fun s : {s : K × K' × K'' // S.R s.1 s.2.1 ∧ T.R s.2.1 s.2.2} => s.2.1).trans
    (T.spec fun s => s.2.2)
  exact ⟨U, fun {x y z} a b => h ⟨(x, y, z), a, b⟩⟩

theorem minorSpecialisation_sum {S : Sp K K'} {x : ι → K} {x' : ι → K'} (h : ∀ s, S.R (x s) (x' s)) : S.R (∑ s, x s) (∑ s, x' s) := by
  obtain ⟨y, rfl, rfl⟩ := Sp.lift h
  exact ⟨∑ s, y s, map_sum .., map_sum ..⟩

theorem exists_valuationSubring_of_minorSpecialisation (S : Sp K K') : ∃ V : ValuationSubring K, ∀ {x x'}, S.R x x' → x ∈ V ∧ (V.valuation x < 1 ↔ x' = 0) := by
  obtain ⟨V, Ω, _, j, f, y, _, h1, h2⟩ := Gauge.exists_place (S.spec fun s : {s : K × K' // S.R s.1 s.2} => s.2)
  refine ⟨V, fun {x x'} h => ?_⟩
  obtain ⟨a, rfl, k⟩ : ∃ a : V, a = x ∧ f a = j x' := ⟨_, h1 ⟨(x, x'), h⟩, h2 _⟩
  refine ⟨a.2, ?_⟩
  rw [← V.valuation_lt_one_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← isUnit_map_iff f, k]; simp

theorem exists_specialisation_extension [IsAlgClosed K'] (S : Sp K K') (y : σ → K)
    (h : ∀ V : ValuationSubring K, (∀ {x x'}, S.R x x' → x ∈ V) → ∀ s, y s ∈ V) :
    ∃ (T : Sp K K') (y' : σ → K'), (∀ {x x'}, S.R x x' → T.R x x') ∧ ∀ s, T.R (y s) (y' s) := by
  obtain ⟨y', k⟩ := (S.spec fun s : {s : K × K' // S.R s.1 s.2} => s.2).extend y fun s =>
    iInf_valuationSubring_superset.le (Subring.mem_iInf.2 fun V => h V.1 (fun {x x'} r => V.2 ⟨⟨(x, x'), r⟩, rfl⟩) s)
  obtain ⟨T, k⟩ := Sp.of_spec k
  exact ⟨T, y', fun {x x'} r => k (.inl ⟨(x, x'), r⟩), fun s => k (.inr s)⟩

theorem bounded_of_mem [IsAlgClosed K] {V : ValuationSubring K} {M : Matrix ι ι K} (h : ∀ J, pminor M J ∈ V) :
    Bounded V.valuation M := by
  have := Gauge.infinite_residue V K
  obtain ⟨d, N, hd, e⟩ := exists_integral_gauge (R := V) (G := M) fun J => ⟨⟨_, h J⟩, rfl⟩
  refine ⟨fun i => V.valuation (d i), by simpa using hd, fun a b => ?_⟩
  rw [← div_le_one₀ (V.valuation.pos_iff.2 (hd b)), ← map_mul, ← map_div₀]
  exact (congrArg V.valuation (congrFun₂ e a b)).ge.trans (V.valuation_le_one _)

def act (b : Bool) (d : ι → K) (M : Matrix ι ι K) : Matrix ι ι K := gauge d (cond b Mᵀ M)

theorem exists_act {P P' : Pair ι K} (h : Equivalent P P') :
    ∃ (b : Bool) (d : ι → K), (∀ i, d i ≠ 0) ∧ P' = fun t => act b d (P t) := by
  obtain ⟨d, hd, h | h⟩ := h
  exacts [⟨false, d, hd, funext h⟩, ⟨true, d, hd, funext h⟩]

variable {d : ι → K}

theorem pminor_act (hd : ∀ i, d i ≠ 0) (b) (M : Matrix ι ι K) : pminor (act b d M) = pminor M := by
  rw [act, pminor_gauge hd]; cases b
  exacts [rfl, pminor_transpose M]

theorem gauge_submatrix (M : Matrix ι ι K) (a b : κ → ι) :
    (gauge d M).submatrix a b = diagonal (d ∘ a) * M.submatrix a b * diagonal (d ∘ b)⁻¹ := by
  ext i j; simp [gauge, div_eq_mul_inv]

theorem rank_act (b) (d : ι → K) (P : Pair ι K) : (diff fun t => act b d (P t)).rank ≤ (diff P).rank := by
  have : (diff fun t => act b d (P t)) = (act b d (diff P)).submatrix id id := by
    ext i j; cases b <;> simp [diff, act, gauge] <;> ring
  rw [this, act, gauge_submatrix]
  refine (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_)
  cases b <;> simp

theorem det_act (hd : ∀ i, d i ≠ 0) {M : Matrix ι ι K} {a a' : κ → ι} (h : (M.submatrix a a').det ≠ 0)
    (h' : (M.submatrix a' a).det ≠ 0) (b) : ((act b d M).submatrix a a').det ≠ 0 := by
  rw [← det_transpose, transpose_submatrix] at h'
  cases b <;> simp [act, gauge_submatrix, prod_eq_zero_iff, hd, h, h']

variable {G : Matrix (Q × H) (Q × H) K} {G' : Matrix (Q × H') (Q × H') K} {φ : H' →* H}

theorem Cover.act (h : Cover G G' φ) (b) (d : Q × H → K) : Cover (act b d G) (act b (d ∘ Prod.map id φ) G') φ := by
  have h : Cover (cond b Gᵀ G) (cond b G'ᵀ G') φ := by cases b; exacts [h, h.transpose]
  have k (δ : φ.ker) : φ δ = 1 := δ.2
  unfold Can.act
  generalize cond b Gᵀ G = A at h ⊢
  generalize cond b G'ᵀ G' = A' at h ⊢
  exact ⟨h.surj, h.prime, fun δ q q' x y => by simp [gauge, k, h.inv],
    fun q q' x y => by simp [gauge, k, ← sum_div, ← Finset.mul_sum, h.push]⟩

theorem sum_fibre (φ : H' →* H) (F : Q × H' → K) (q y) :
    ∑ b with Prod.map id φ b = (q, φ y), F b = ∑ δ : φ.ker, F (q, δ * y) := by
  refine (sum_bij (fun (δ : φ.ker) _ => (q, δ * y)) (fun δ _ => by simp [φ.mem_ker.1 δ.2]) (by simp) ?_ (by simp)).symm
  rintro ⟨q', x⟩ h
  obtain ⟨rfl, k⟩ : q' = q ∧ φ x = φ y := by simpa using h
  obtain ⟨δ, rfl⟩ := exists_ker k.symm
  exact ⟨δ, mem_univ _, rfl⟩

theorem Cover.pushes (h : Cover G G' φ) : Pushes (Prod.map id φ) G' G := by
  rintro ⟨q, x⟩ ⟨q', y⟩
  obtain ⟨y, rfl⟩ := h.surj y
  rw [sum_fibre, h.push]; rfl

variable [IsAlgClosed K] {r : ℕ}

theorem lift_pair [Uncountable K] [Finite σ] {P₀ P g : Pair ι K} (h₀ : General r P₀) (e : polys P = polys P₀)
    (hP : (diff P).rank ≤ r) (hg : (diff g).rank ≤ r) {S : Sp K K} (hS : ∀ x, S.R (polys g x) (polys P x))
    {y y' : σ → K} (hy : ∀ s, S.R (y s) (y' s)) :
    ∃ (P₁ : Pair ι K) (T : Sp K K), Equivalent g P₁ ∧ (∀ t, T.M (P₁ t) (P t)) ∧ ∀ s, T.R (y s) (y' s) := by
  rw [e] at hS
  obtain ⟨b, d, hd, rfl⟩ := exists_act (h₀.unique (.refl _) h₀.rank_le hP e)
  obtain ⟨P₁, h1, h2, h3⟩ := h₀.exists_pair (a := polys g) (y := y) (y' := y') (fun f hf => hf K g hg)
    (S.spec (Sum.rec hS hy))
  obtain ⟨d', hd'⟩ := exists_generic (σ' := ι) (Sum.elim (ents P₁) y)
  obtain ⟨T, hT⟩ := Sp.of_spec (hd' K _ d h3)
  refine ⟨fun t => act b d' (P₁ t), T, h₀.unique (S.spec hS) hg ((rank_act ..).trans h2) ?_, fun t i j => ?_,
    fun s => hT (.inl (.inr s))⟩
  · exact h1 ▸ funext fun x => congrFun (pminor_act (d := d') (fun i => (hT (.inr i)).ne_zero (hd i)) b _) _
  · refine ((hT (.inr i)).mul ?_).div (hT (.inr j)) (hd j)
    cases b; exacts [hT (.inl (.inl (t, i, j))), hT (.inl (.inl (t, j, i)))]

theorem extend_cover {S : Sp K K} {P G : Pair (Q × H) K} {P' : Pair (Q × H') K} (c : ∀ t, Cover (P t) (P' t) φ)
    (hS : ∀ t, S.M (P t) (G t)) (irr : ∀ t, Irred (G t)) {a : Bool → Finset (Q × H') → K}
    (ha : ∀ t J, S.R (pminor (P' t) J) (a t J)) :
    ∃ (T : Sp K K) (G' : Pair (Q × H') K), (∀ {x x'}, S.R x x' → T.R x x') ∧
      ∀ t, T.M (P' t) (G' t) ∧ Cover (G t) (G' t) φ ∧ pminor (G' t) = a t := by
  obtain ⟨T, y, le, hT⟩ := exists_specialisation_extension S (ents P') fun V hV ⟨t, i, j⟩ => by
    suffices P' t i j ∈ (algebraMap V K).range by obtain ⟨z, hz⟩ := this; exact (hz ▸ z.2 : P' t i j ∈ V)
    refine integral_of_pushes (R := V) (g := of fun a b => ⟨_, hV (hS t a b)⟩)
      (Function.surjective_id.prodMap (c t).surj) (fun J => ⟨⟨_, hV (ha t J)⟩, rfl⟩) ?_ (c t).pushes
      (fun X h1 h2 => ?_) i j
    · rintro ⟨q, x⟩ ⟨q', y⟩ h
      obtain ⟨rfl, k⟩ : q = q' ∧ φ x = φ y := by simpa using h
      obtain ⟨δ, rfl⟩ := exists_ker k
      exact ⟨(Equiv.refl _).prodCongr (.mulLeft δ.1), rfl, funext fun ⟨_, _⟩ => by simp [φ.mem_ker.1 δ.2],
        Matrix.ext fun _ _ => (c t).inv δ _ _ _ _⟩
    · obtain ⟨a, ha, b, hb, n⟩ := irr t X h1 h2
      exact ⟨a, ha, b, hb, (IsLocalRing.residue_ne_zero_iff_isUnit _).2 (isUnit_iff_exists_inv.2
        ⟨⟨_, hV ((hS t a b).inv n)⟩, Subtype.ext (mul_inv_cancel₀ ((hS t a b).ne_zero n))⟩)⟩
  refine ⟨T, Gauge.pairOfEntries y, le, fun t => ?_⟩
  have m : T.M (P' t) (Gauge.pairOfEntries y t) := fun i j => hT (t, i, j)
  exact ⟨m, ⟨(c t).surj, (c t).prime, fun δ q q' x y => (m _ _).unique (m _ _) ((c t).inv ..),
    fun q q' x y => (minorSpecialisation_sum fun _ => m _ _).unique (le (hS t _ _)) ((c t).push ..)⟩,
    funext fun J => (m.pminor J).unique (le (ha t J)) rfl⟩

variable [CharZero K] [IsAlgClosed K'] {g : Matrix Q Q K} {U : Pair Q K'} {S : Sp K K'} {t : Bool}

theorem exists_alt (alt : ∀ a b, g b a = -g a b) (hU : Rigid (U t)) (h : ∀ J, S.R (pminor g J) (pminor (U t) J)) :
    ∃ (T : Sp K K') (b : Bool) (d : Q → K'), (∀ i, d i ≠ 0) ∧ (∀ {x x'}, S.R x x' → T.R x x') ∧ T.M g (act b d (U t)) := by
  obtain ⟨T, y, le, hT⟩ := exists_specialisation_extension S (fun x : Q × Q => g x.1 x.2) fun V hV ⟨a, b⟩ => by
    obtain rfl | n := eq_or_ne a b
    · simp [CharZero.eq_neg_self_iff.1 (alt a a)]
    have : br (pminor g) a b ∈ V := hV ((h _).sub ((h _).mul (h _)))
    rw [bracket_principalMinor _ n, alt a b, mul_neg, neg_neg, ← sq, ← V.valuation_le_one_iff, map_pow] at this
    exact (V.valuation_le_one_iff _).1 ((pow_le_one_iff two_ne_zero).1 this)
  have m : T.M g (of fun a b => y (a, b)) := fun a b => hT (a, b)
  obtain ⟨d, hd, e | e⟩ := hartfiel_loewy hU (funext fun J => (m.pminor J).unique (le (h J)) rfl) <;> rw [e] at m
  exacts [⟨T, false, d, hd, le, m⟩, ⟨T, true, d, hd, le, m⟩]

theorem univ_det (hU : IsUniv id r U) (t) {e : κ ⊕ κ → Q} (he : Function.Injective e) :
    ((U t).submatrix (e ∘ .inr) (e ∘ .inl)).det ≠ 0 := by
  let E : Matrix Q Q K' := of fun a b => if ∃ i, e (.inr i) = a ∧ e (.inl i) = b then 1 else 0
  obtain ⟨S, h⟩ := Sp.of_spec (hU.spec (fun _ => E - Eᵀ) ⟨fun _ a b => by simp, by simp [diff]⟩)
  refine (Sp.M.det (S := S) (G' := 1) fun i j => ?_).ne_zero (by simp)
  simpa [ents, E, he.eq_iff, one_apply] using h (t, e (.inr i), e (.inl j))

theorem exists_huge (alt : ∀ a b, g b a = -g a b) (hU : IsUniv id r U) (rU : Rigid (U t)) {ε : K} (hε : S.R ε 0)
    (h : ∀ J, S.R (pminor (ε • g) J) (pminor (U t) J)) :
    ∃ V : ValuationSubring K, Huge V.valuation g ∧ ∀ {x x'}, S.R x x' → x ∈ V := by
  obtain ⟨T, b, d, hd, le, m⟩ := exists_alt (g := ε • g) (fun a b => by simp [alt a b]) rU h
  obtain ⟨V, hV⟩ := exists_valuationSubring_of_minorSpecialisation T
  refine ⟨V, fun k e he R hR z => ?_, fun r => (hV (le r)).1⟩
  replace m := m.submatrix (e ∘ .inr) (e ∘ .inl)
  refine det_act hd (univ_det hU t he) (univ_det hU t (he.comp (Equiv.sumComm _ _).injective)) b ((hV m.det).2.1 ?_)
  let A : Matrix _ _ V := of fun i j => ⟨_, (hV (m i j)).1⟩
  let E : Matrix _ _ V := of fun i j => ⟨_, (V.valuation_le_one_iff _).1 (hR i j)⟩
  lift ε to V using (hV (le hε)).1
  have e0 : IsLocalRing.residue V ε = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).2 ((V.valuation_lt_one_iff ε).2 ((hV (le hε)).2.2 rfl))
  have d0 : (A - ε • E).det = 0 := V.subtype_injective (by
    rw [RingHom.map_det, show V.subtype.mapMatrix (A - ε • E) = (ε : K) • R by ext i j; simp [A, E]; ring,
      det_smul, z]; simp)
  have : IsLocalRing.residue V A.det = IsLocalRing.residue V (A - ε • E).det := by
    rw [RingHom.map_det, RingHom.map_det]; congr 1; ext i j; simp [e0]
  rw [d0, map_zero, IsLocalRing.residue_eq_zero_iff, V.valuation_lt_one_iff] at this
  exact (congrArg V.valuation (V.subtype.map_det A)).ge.trans_lt this

end ArtinSoluble.G.Can
