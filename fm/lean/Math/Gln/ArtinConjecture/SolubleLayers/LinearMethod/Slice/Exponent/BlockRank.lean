import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.AbelianLayers.Blocks
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Gauge
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.SkewPairs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.Defs
namespace ArtinSoluble.G.Can.Exp.SliceExponent₂
open Matrix Charts
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (V : L.SliceTheory.Val p Ω) {ι Δ : Type} [Fintype ι] [DecidableEq ι]
  [CommGroup Δ] [Fintype Δ] [DecidableEq Δ] (ω : Δ →* V.Oˣ) (σ : Δ)

attribute [-simp] ValuationSubring.algebraMap_apply

theorem inc_inj : Function.Injective V.inc := Subtype.val_injective

structure Artin (a : (Δ →* V.Oˣ) → Finset ι → V.O) (A : Finset (ι × Δ) → V.O) : Prop where
  ω_σ : ω σ = -1
  σ_sq : σ * σ = 1
  gen : ∀ g, ω g = 1 ∨ ω (g * σ) = 1
  red_char : ∀ (x : Δ →* V.Oˣ) g, ω g = 1 → V.red (x g) = 1
  one : ∀ x, a x ∅ = 1
  conn : ∀ x, Connected (V.red ∘ a x)
  red_eq : ∀ x y, V.red ∘ a x = V.red ∘ a y ↔ x σ = y σ
  inj : ∀ x y, x σ = 1 → y σ = 1 → a x = a y → x = y
  artin : ∀ (Δ' : Type) [CommGroup Δ'] [Fintype Δ'] [DecidableEq Δ'] (f : Δ →* Δ'), Function.Surjective f →
    f.ker ≤ ω.ker → ∃ b : (Δ →* V.Oˣ) → Finset (ι × Δ') → Ω, (∀ x, b x ∅ = 1) ∧
      (∀ t, ev (V.inc ∘ A) (t ∘ Prod.map id f) = 0 ↔ ∃ x, ev (b x) t = 0) ∧
      ∀ x t, ev (b x) (t ∘ Prod.fst) = 0 ↔ ∃ y : Δ →* V.Oˣ, (∀ g ∈ f.ker, y g = x g) ∧ ev (V.inc ∘ a y) t = 0

structure Sol (a : Finset ι → V.O) (A : Finset (ι × Δ) → V.O) (G : Matrix (ι × Δ) (ι × Δ) Ω) : Prop where
  inv : Inv G
  poly : pminor G = V.inc ∘ A
  base : pminor (blk G (1 : Δ →* V.Oˣ)) = V.inc ∘ a
  alt : ∀ i j, blk G (1 : Δ →* V.Oˣ) j i = -blk G (1 : Δ →* V.Oˣ) i j

variable {V ω σ}
section
variable {a : (Δ →* V.Oˣ) → Finset ι → V.O} {A : Finset (ι × Δ) → V.O} {G : Matrix (ι × Δ) (ι × Δ) Ω}
  (h : Artin V ω σ a A) (s : Sol V (a 1) A G) {x y η : Δ →* V.Oˣ}
include h

theorem Artin.sign (x : Δ →* V.Oˣ) : x σ = 1 ∨ x σ = -1 :=
  (Units.inv_eq_self_iff _).1 (inv_eq_of_mul_eq_one_left (by rw [← map_mul, h.σ_sq, map_one]))

theorem Artin.hom_ext {H : Type} [Group H] {x y : Δ →* H} (h1 : ∀ g, ω g = 1 → x g = y g) (h2 : x σ = y σ) : x = y :=
  MonoidHom.ext fun g => (h.gen g).elim (h1 g) fun e => by simpa [h2] using h1 _ e

theorem Artin.connected (x) : Connected (V.inc ∘ a x) := (h.conn x).of_spec (.of_inj V.inc (inc_inj V) V.red (a x))

include s

theorem Artin.integral : ∃ G₀ : Matrix (ι × Δ) (ι × Δ) V.O, G₀.map V.inc = G := by
  have : ∀ i j, ∃ z, V.inc z = blk G (1 : Δ →* V.Oˣ) i j := fun i j => by
    rcases eq_or_ne i j with rfl | e
    · exact ⟨_, (congrFun s.base {i}).symm.trans (principalMinor_singleton _ _)⟩
    · refine IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow two_pos ?_
      suffices e : blk G (1 : Δ →* V.Oˣ) i j ^ 2 = V.inc (br (a 1) i j) by rw [e]; exact isIntegral_algebraMap
      have := bracket_principalMinor (blk G (1 : Δ →* V.Oˣ)) e
      rw [s.base, s.alt i j] at this
      simpa [br, sq] using this.symm
  obtain ⟨g, hg⟩ : ∃ g : Matrix ι ι V.O, g.map V.inc = blk G (1 : Δ →* V.Oˣ) := by
    choose g hg using this
    exact ⟨g, funext₂ hg⟩
  have h1 : pminor (g.map V.red) = V.red ∘ a 1 := funext fun J => by
    rw [principalMinor_map₂]; exact congrArg _ ((inc_inj V) (by rw [← principalMinor_map₂, hg, s.base]; rfl))
  choose G₀ hG using integral_of_pushes (G := G) (g := g) Prod.fst_surjective (fun J => ⟨_, (congrFun s.poly J).symm⟩)
    s.inv.perm (fun k q => by
      rw [hg, Finset.sum_filter, Fintype.sum_prod_type_right]
      exact (Fintype.sum_equiv (.mulLeft k.2) _ _ fun d => by rw [← s.inv _ _ k.2]; simp).symm)
    fun X h2 h3 => by
      simpa [← V.isUnit_iff] using (h1 ▸ h.conn 1 : Connected (pminor (g.map V.red))).irred X h2 h3
  exact ⟨G₀, funext₂ hG⟩

theorem Artin.sign_congr {η'} (e : x σ = y σ) (hx : pminor (blk G x) = V.inc ∘ a η) (hy : pminor (blk G y) = V.inc ∘ a η') :
    η σ = η' σ := by
  obtain ⟨G, rfl⟩ := h.integral s
  have key : ∀ {x η : Δ →* V.Oˣ}, pminor (blk (G.map V.inc) x) = V.inc ∘ a η → V.red ∘ a η =
      pminor (of fun q q' => ∑ g, V.red (G (q, 1) (q', g)) * ((Units.map V.red.toMonoidHom).comp x g).1) := fun {x η} hx => by
    funext J
    have : a η J = pminor (of fun q q' => ∑ g, G (q, 1) (q', g) * x g) J := (inc_inj V) (by
      rw [← principalMinor_map₂]; refine (congrFun hx J).symm.trans ?_; congr 1; ext; simp [blk])
    rw [Function.comp_apply, this, ← principalMinor_map₂]; congr 1; ext; simp
  rw [← h.red_eq, key hx, key hy, h.hom_ext (x := (Units.map V.red.toMonoidHom).comp x)
    (y := (Units.map V.red.toMonoidHom).comp y) (fun g hg => Units.ext (by simp [h.red_char _ g hg])) (by simp [e])]

variable [Nontrivial ι] [Roots V.O]
attribute [local instance] finite_dual

theorem Artin.exists_blk (η) : ∃ x : Δ →* V.Oˣ, pminor (blk G x) = V.inc ∘ a η := by
  let _ := Fintype.ofFinite (Δ →* V.Oˣ)
  obtain ⟨b, -, h1, h2⟩ := h.artin Δ (.id _) Function.surjective_id (by simp)
  refine (exists_eq_of_zeros (h.connected η) (by simp [h.one]) (fun x : Δ →* V.Oˣ => pminor_empty (blk G x))
    (P := (· ∈ Finset.univ)) fun t ht => ?_).imp fun _ h => h.2
  rw [← Finset.prod_eq_zero_iff, ← s.inv.blocks.1, s.poly]
  exact (h1 (t ∘ Prod.fst)).2 ⟨η, (h2 η t).2 ⟨η, fun _ _ => rfl, ht⟩⟩

theorem Artin.sign_eq (hx : pminor (blk G x) = V.inc ∘ a η) : η σ = x σ := by
  rcases h.sign x with e | e
  · exact (h.sign_congr s (y := 1) e hx s.base).trans e.symm
  obtain ⟨y, hy⟩ := h.exists_blk s ω
  rcases h.sign y with e' | e'
  · simpa [h.ω_σ] using h.sign_congr s (y := 1) e' hy s.base
  · rw [h.sign_congr s (e.trans e'.symm) hx hy, e, h.ω_σ]

theorem Artin.once (hx : x σ = 1) :
    (∃ η, pminor (blk G x) = V.inc ∘ a η) ∧ ∀ y, pminor (blk G y) = pminor (blk G x) → y = x := by
  choose ψ hψ using h.exists_blk s
  have sj := (((Set.toFinite {x : Δ →* V.Oˣ | x σ = 1}).injOn_iff_bijOn_of_mapsTo (f := ψ)
    fun η e => (h.sign_eq s (hψ η)).symm.trans e).1 fun η e η' e' k =>
      h.inj _ _ e e' ((inc_inj V).comp_left (by simp only [← hψ, k]))).surjOn
  obtain ⟨η, e, rfl⟩ := sj hx
  refine ⟨⟨η, hψ η⟩, fun y hy => ?_⟩
  rw [hψ] at hy
  obtain ⟨η', e', rfl⟩ := sj ((h.sign_eq s hy).symm.trans e)
  rw [h.inj _ _ e' e ((inc_inj V).comp_left ((hψ η').symm.trans hy))]

theorem Artin.inj' (e : η σ = 1) (k : V.inc ∘ a y = V.inc ∘ a η) : y = η :=
  have k := (inc_inj V).comp_left k
  h.inj _ _ (((h.red_eq _ _).1 (by rw [k])).trans e) e k

theorem Artin.coset (e : x σ = 1) (hx : pminor (blk G x) = V.inc ∘ a η) {N : Subgroup Δ} (hN : N ≤ ω.ker) (t) :
    (∃ y : Δ →* V.Oˣ, N ≤ y.eqLocus x ∧ ev (pminor (blk G y)) t = 0) ↔
      ∃ y : Δ →* V.Oˣ, N ≤ y.eqLocus η ∧ ev (V.inc ∘ a y) t = 0 := by
  classical
  obtain ⟨b, b1, h1, h2⟩ := h.artin (Δ ⧸ N) _ (QuotientGroup.mk'_surjective N) (by rwa [QuotientGroup.ker_mk'])
  obtain ⟨z, hz⟩ := s.inv.coset (QuotientGroup.mk'_surjective N) (hx ▸ h.connected η) (h.once s e).2 b1
    fun t => s.poly ▸ (h1 t).1
  simp only [h2, QuotientGroup.ker_mk'] at hz
  obtain ⟨η', h3, h4⟩ := exists_eq_of_zeros (h.connected η) (by simp [h.one]) (b := fun y => V.inc ∘ a y)
    (by simp [h.one]) fun t ht => (hz t).2 ⟨x, fun _ _ => rfl, hx ▸ ht⟩
  obtain rfl := h.inj' s ((h.sign_eq s hx).trans e) h4
  exact (hz t).symm.trans (exists_congr fun y => and_congr_left' (forall₂_congr fun g hg => by rw [← h3 g hg]; rfl))

theorem Artin.exists_in_coset (e : x σ = 1) (hx : pminor (blk G x) = V.inc ∘ a η) {N : Subgroup Δ} (hN : N ≤ ω.ker)
    {η' : Δ →* V.Oˣ} (k : N ≤ η'.eqLocus η) : ∃ y : Δ →* V.Oˣ, N ≤ y.eqLocus x ∧ pminor (blk G y) = V.inc ∘ a η' :=
  exists_eq_of_zeros (h.connected η') (by simp [h.one]) (fun _ => pminor_empty _)
    fun t ht => (h.coset s e hx hN t).2 ⟨η', k, ht⟩

theorem Artin.mul_ω (e : x σ = 1) (hx : pminor (blk G x) = V.inc ∘ a η) : pminor (blk G (x * ω)) = V.inc ∘ a (η * ω) := by
  obtain ⟨y, h1, h2⟩ := h.exists_in_coset s e hx le_rfl (η' := η * ω) fun g hg => mul_eq_left.2 hg
  rwa [h.hom_ext (x := y) (y := x * ω) (fun g hg => (h1 hg).trans (mul_eq_left.2 hg).symm)
    (by simp [← h.sign_eq s h2, h.sign_eq s hx])] at h2

theorem Artin.eq_iff {η'} (e : x σ = 1) (e' : y σ = 1) (hx : pminor (blk G x) = V.inc ∘ a η)
    (hy : pminor (blk G y) = V.inc ∘ a η') (g : Δ) : η' g = η g ↔ y g = x g := by
  wlog hg : ω g = 1 generalizing g
  · simpa [h.sign_eq s hx, h.sign_eq s hy, e, e'] using this _ ((h.gen g).resolve_left hg)
  have hN : Subgroup.zpowers g ≤ ω.ker := Subgroup.zpowers_le.2 hg
  refine ⟨fun k => ?_, fun k => ?_⟩
  · obtain ⟨z, h1, h2⟩ := h.exists_in_coset s e hx hN (η' := η') (Subgroup.zpowers_le.2 k)
    obtain rfl := (h.once s e').2 z (h2.trans hy.symm)
    exact Subgroup.zpowers_le.1 h1
  · obtain ⟨z, h1, h2⟩ := exists_eq_of_zeros (h.connected η') (by simp [h.one]) (b := fun y => V.inc ∘ a y)
      (by simp [h.one]) fun t ht => (h.coset s e hx hN t).1 ⟨y, Subgroup.zpowers_le.2 k, hy ▸ ht⟩
    obtain rfl := h.inj' s ((h.sign_eq s hy).trans e') h2
    exact Subgroup.zpowers_le.1 h1

theorem Artin.exists_exp {n : ℕ} [NeZero n] {τ : Δ} (e : y σ = 1) (hτ : IsPrimitiveRoot (y τ) n) (hn : ∀ g, y g ^ n = 1) :
    ∃ m : ℕ, m.Coprime n ∧ pminor (blk G y) = V.inc ∘ a (y ^ m) ∧
      ∀ x : Δ →* V.Oˣ, x σ = 1 → x τ = 1 → (∀ g, x g ^ n = 1) → pminor (blk G x) = V.inc ∘ a (x ^ m) := by
  obtain ⟨y', hy⟩ := (h.once s e).1
  have k1 : ∀ g, y' g = 1 ↔ y g = 1 := h.eq_iff s (x := 1) rfl e s.base hy
  obtain ⟨m, -, hm⟩ := hτ.eq_pow_of_mem_rootsOfUnity (ξ := y' τ) (by rw [mem_rootsOfUnity, ← map_pow, k1, map_pow, hn])
  have hit : ∀ g z, z ^ n = 1 → ∃ k : ℕ, y (g * τ ^ k) = z := fun g z hz =>
    (hτ.eq_pow_of_mem_rootsOfUnity (ξ := z / y g) (by simp [div_pow, hz, hn])).imp fun k hk => by simp [hk.2]
  have cop : m.Coprime n := (hτ.pow_iff_coprime (NeZero.pos n) m).1 (by
    rw [hm, IsPrimitiveRoot.iff_def]
    simpa only [IsPrimitiveRoot.iff_def, ← map_pow, k1] using hτ)
  obtain rfl : y' = y ^ m := MonoidHom.ext fun g => by
    obtain ⟨k, hk⟩ := hit g 1 (one_pow _)
    have : y' (g * τ ^ k) = (y ^ m) (g * τ ^ k) := by rw [(k1 _).2 hk, MonoidHom.pow_apply, hk, one_pow]
    rwa [map_mul, map_mul, map_pow, map_pow, MonoidHom.pow_apply y m τ, hm, mul_left_inj] at this
  refine ⟨m, cop, hy, fun x ex xτ xn => ?_⟩
  obtain ⟨x', hx⟩ := (h.once s ex).1
  refine hx.trans (congrArg (V.inc ∘ a ·) (MonoidHom.ext fun g => ?_))
  obtain ⟨k, hk⟩ := hit g _ (xn g)
  have := (h.eq_iff s e ex hy hx (g * τ ^ k)).2 (by rw [hk]; simp [xτ])
  rw [MonoidHom.pow_apply, hk] at this
  simpa [(h.eq_iff s (x := 1) rfl ex s.base hx τ).2 xτ] using this

theorem Artin.exists_char (x : Δ →* V.Oˣ) : ∃ η, pminor (blk G x) = V.inc ∘ a η := by
  rcases h.sign x with e | e
  · exact (h.once s e).1
  · replace e : (x / ω) σ = 1 := by simp [e, h.ω_σ]
    obtain ⟨η, k⟩ := (h.once s e).1
    exact ⟨η * ω, by simpa using h.mul_ω s e k⟩
end

theorem rank_blk_le [Nontrivial ι] [Roots V.O]
    {a : Bool → (Δ →* V.Oˣ) → Finset ι → V.O} {A : Bool → Finset (ι × Δ) → V.O} {G : Pair (ι × Δ) Ω}
    (h : ∀ t, Artin V ω σ (a t) (A t)) (s : ∀ t, Sol V (a t 1) (A t) (G t)) {r : ℕ} {U : Pair ι V.κ} (hU : General r U)
    (full : ∀ x, Spec (fun k : Bool × Finset ι => V.red (a k.1 x k.2)) (polys U))
    (hr : (diff G).rank ≤ Fintype.card Δ * r) (x : Δ →* V.Oˣ) : (diff fun t => blk (G t) x).rank ≤ r := by
  let _ := @Fintype.ofFinite (Δ →* V.Oˣ) finite_dual
  have h1 : ∀ x : Δ →* V.Oˣ, r ≤ (diff fun t => blk (G t) x).rank := fun x => by
    choose η hη using fun t => (h t).exists_char (s t) x
    exact hU.le_rank (((Spec.of_inj V.inc (inc_inj V) V.red fun k : Bool × Finset ι => a k.1 (η k.1) k.2).congr
      (fun k => (congrFun (hη k.1) k.2).symm)
      fun k => congrFun (((h k.1).red_eq _ _).2 ((h k.1).sign_eq (s k.1) (hη k.1))) k.2).trans (full x))
  have h2 : Inv (diff G) := fun q q' k g g' => by simp [diff, (s _).inv q q' k g g']
  have h3 : ∀ x : Δ →* V.Oˣ, blk (diff G) x = diff fun t => blk (G t) x := fun x => by ext; simp [diff, blk, sub_mul]
  rw [(h2.blocks (O := V.O)).2,
    ← Fintype.card_congr (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity Δ V.O).some.toEquiv] at hr
  by_contra! hx
  exact hr.not_gt (by simpa [h3] using Finset.sum_lt_sum (s := .univ) (fun x _ => h1 x) ⟨x, by simp, hx⟩)

end ArtinSoluble.G.Can.Exp.SliceExponent₂
