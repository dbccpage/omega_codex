import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Hypotheses
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.LayersAndTori
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Enlargement
noncomputable section
namespace ArtinSoluble.D
open Lines Matrix Filter
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {D : Fields p} {Y : Data D} {L L' : D.TotallyRealLayer} {J B B' W : Finset (Marked p)} {q : Marked p}
  {R A : Type} [CommRing R] [Algebra ℤ_[p] R] [CommRing A] [Algebra (Qp p) A] {K : LimitField p} {g : 𝔾 p}

namespace Task

def form (Δ : Finset (Marked p) → R) (J W : Finset (Marked p)) (b : Marked p → ℤ_[p]) : R :=
  ∑ I ∈ W.powerset, (∏ q ∈ W \ I, -b q) • Δ (J ∪ I)

theorem form_insert (Δ : Finset (Marked p) → R) (b) (h : q ∉ W) :
    form Δ J (insert q W) b = form Δ (insert q J) W b - b q • form Δ J W b := by
  simp only [form]
  rw [Finset.sum_powerset_insert h, ← Finset.sum_add_distrib, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [Finset.insert_sdiff_of_notMem _ fun k => h (Finset.mem_powerset.1 hI k), Finset.insert_sdiff_insert,
    Finset.sdiff_insert_of_notMem h, Finset.prod_insert (by simp [h]), Finset.union_insert, Finset.insert_union]
  module

def both (g : 𝔾 p) (Z : Finset (Marked p)) : Finset (Marked p) := Z.biUnion fun z => {z, bar g z}

theorem mem_both {Z} : q ∈ both g Z ↔ ∃ z ∈ Z, q = z ∨ q = bar g z := by simp [both]

structure IsSplit (K : LimitField p) (g : 𝔾 p) (Ln : Set (Marked p)) (J Z : Finset (Marked p)) : Prop where
  mem : ∀ z ∈ Z, z ∈ Ln ∧ bar g z ∈ Ln ∧ z.w.D ≤ K.toSubgroup ∧ ∀ a ∈ J, a.w.char ≠ z.w.char
  inj : ∀ z ∈ Z, ∀ z' ∈ Z, z.w.char = z'.w.char → z = z'

theorem IsSplit.ne {Ln Z} (h : IsSplit K g Ln J Z) : ∀ b ∈ both g Z, ∀ a ∈ J, a.w.char ≠ b.w.char := fun b hb a ha => by
  obtain ⟨z, hz, rfl | rfl⟩ := mem_both.1 hb <;> simpa using (h.mem _ hz).2.2.2 a ha

theorem exists_form [IsLocalRing R] {ν : Type} [Fintype ν] [DecidableEq ν] {ρ ρ' : MatRep K.toSubgroup ν R} {Ln ℓ e}
    {c : IsConj K g} {Φ ζ ζ'} (t : TwistSetting ρ ρ' Ln ℓ e c Φ ζ ζ') {Δ k} (h : Corank ρ ρ' Ln ℓ e Δ J k)
    {Ln' : Set (Marked p)} (sub : Ln ⊆ Ln') (hJ : ∀ q ∈ J, q ∈ Ln') (dJ : Distinct K J)
    (hA : ∀ J : Finset _, (∀ q ∈ J, q ∈ Ln') → Distinct K J → Adjugate ρ ρ' Ln ℓ e Δ J) {I : Ideal R} {δ} (hI : δ ∉ I)
    (hδ : Odd k → (δ • 1, 0) ∈ Submodule.span R (Set.range fun g => (ρ g, ρ' (Φ.θ g)))) :
    ∃ (Z : _) (y : Marked p → ℤ_[p]), IsSplit K g Ln' J Z ∧
      ∀ b : Marked p → ℤ_[p], (∀ z ∈ Z, b z = y z ∧ b (bar g z) = -y z) → form Δ J (both g Z) b ∉ I := by
  induction k using Nat.strong_induction_on generalizing J with | _ k ih => ?_
  by_cases h0 : Δ J ∉ I
  · exact ⟨∅, 0, ⟨by simp, by simp⟩, fun b _ => by simpa [form, both]⟩
  rw [not_not] at h0
  have ev : ∀ x ∈ Φ.H, ∀ᶠ z in near K (x * c.φ : K.toSubgroup), z.w.D ≤ K.toSubgroup →
      z ∈ Ln' ∧ bar g z ∈ Ln' ∧ z.w.D ≤ K.toSubgroup ∧ ∀ a ∈ J, a.w.char ≠ z.w.char := fun x hx => by
    filter_upwards [t.lines x hx, c.tendsto x (t.lines _ (t.θ ▸ Φ.θ_mem x hx)), near_le_fresh (fresh_ne J)] with z a b d e
    exact ⟨sub a, sub b, e, d⟩
  rcases k with _ | _ | k
  · exact (hI (I.mem_of_dvd h.isUnit.dvd h0)).elim
  · contrapose! hI
    refine t.mem_of_corank_one h (hA J hJ dJ) (hδ odd_one) h0 fun x hx => (ev x hx).mono fun z hz hD => ?_
    have key : ∀ y : ℤ_[p], Δ (insert (bar g z) (insert z J)) + y • Δ (insert z J) - y • (Δ (insert (bar g z) J) + y • Δ J) ∈ I := by
      intro y
      obtain ⟨b, hb, m⟩ := hI {z} (fun _ => y) ⟨by simpa using hz hD, by simp⟩
      rw [both, Finset.singleton_biUnion, form_insert _ _ (by simpa using ne_bar c.not_mem hD), ← insert_empty_eq,
        form_insert _ _ (by simp), form_insert _ _ (by simp)] at m
      simpa [form, hb z (by simp)] using m
    convert add_mem (sub_mem (key 1) (key 0)) h0 using 1
    module
  obtain ⟨x, hx, h⟩ := t.corank_pair h
  obtain ⟨z, hD, h1, h2⟩ := ((frequently_split (x * c.φ).2 (by simp [t.eps x hx, c.eps])).and_eventually ((ev x hx).and h)).exists
  specialize h1 hD
  obtain ⟨Z, y, hZ, hy⟩ := ih k (by omega) (h2 hD) (Finset.forall_mem_union.2 ⟨hJ, by simp [h1.1, h1.2.1]⟩)
    (dJ.union (.pair c.not_mem hD) (by simpa using h1.2.2.2)) fun o => hδ (o.add_even even_two)
  have nz : ∀ a ∈ Z, z.w.char ≠ a.w.char := fun a ha => (hZ.mem a ha).2.2.2 z (by simp)
  refine ⟨insert z Z, Function.update y z 0, ⟨(Finset.forall_mem_insert ..).2 ⟨h1, fun a ha => ?_⟩, ?_⟩, fun b hb => ?_⟩
  · obtain ⟨a, b, c, d⟩ := hZ.mem a ha
    exact ⟨a, b, c, fun a ha => d a (by simp [ha])⟩
  · simp only [Finset.mem_insert]
    rintro a (rfl | ha) b (rfl | hb) e
    exacts [rfl, (nz b hb e).elim, (nz a ha e.symm).elim, hZ.inj a ha b hb e]
  have n1 : z ∉ both g Z := fun m => hZ.ne _ m _ (by simp) rfl
  have n2 : bar g z ∉ both g Z := fun m => hZ.ne _ m _ (by simp) rfl
  rw [show both g (insert z Z) = insert z (insert (bar g z) (both g Z)) by simp [both],
    form_insert _ _ (by simp [n1, ne_bar c.not_mem hD]), form_insert _ _ n2]
  simpa [hb z (by simp), Finset.insert_comm] using hy b fun a ha => by
    simpa [show a ≠ z from fun e => nz a ha (e ▸ rfl)] using hb a (by simp [ha])

theorem choose_of_moment {G : Type} (m : (G → Qp p) →ₗ[Qp p] A) (F : G → Qp p) (l : G → ℤ_[p]) {n : ℕ} {c : A}
    (h : ∀ j ≤ n, m (F * up l ^ j) = if j = n then j.factorial • c else 0) {j : ℕ} (hj : j ≤ n) :
    m (F * up fun g => Ring.choose (l g) j) = if j = n then c else 0 := by
  have : j.factorial • (F * up fun g => Ring.choose (l g) j) =
      ∑ i ∈ Finset.range (j + 1), (descPochhammer ℤ j).coeff i • (F * up l ^ i) := by
    ext g
    have := congrArg (F g * zq ·) (Ring.descPochhammer_eq_factorial_smul_choose (l g) j).symm
    rw [← Polynomial.aeval_eq_smeval, Polynomial.aeval_eq_sum_range, descPochhammer_natDegree] at this
    simpa [Finset.mul_sum, mul_left_comm (F g)] using this
  have := congrArg m this
  simp only [map_nsmul, map_sum, map_zsmul] at this
  have lead : (descPochhammer ℤ j).coeff j = 1 := by simpa using (monic_descPochhammer ℤ j).coeff_natDegree
  rw [Finset.sum_range_succ, Finset.sum_eq_zero fun i hi => by
    have := Finset.mem_range.1 hi
    rw [h i (by omega), if_neg (by omega), smul_zero], h j hj, lead, zero_add, one_smul] at this
  refine smul_right_injective A ((Nat.cast_ne_zero (R := Qp p)).2 j.factorial_ne_zero) ?_
  simpa only [Nat.cast_smul_eq_nsmul, smul_ite, smul_zero] using this

theorem exists_torus {𝒯 : Torus Y L} {Z} (hZ : IsSplit L.K D.g₀ 𝒯.Lines J Z) {P T Q} (hQ : AuxSet L.K D.g₀ P T Q)
    (hT : lev L.K ∅ (both D.g₀ Z) ⊆ T) (𝒯₁ : Torus Y L) (s : Q ⊆ 𝒯₁.S) (y : Marked p → ℤ_[p]) :
    ∃ 𝒯', 𝒯₁.TorusEnlargement 𝒯' ∧ 𝒯'.S = lev L.K 𝒯₁.S (both D.g₀ Z) ∧ ∃ i : Fin 𝒯'.k, 𝒯₁.k ≤ i ∧
      (∀ q ∈ both D.g₀ Z, 𝒯'.l i (inK _ q.τ) = 1) ∧ ∀ z ∈ Z, 𝒯'.l i (inK _ z.φ) = y z ∧ 𝒯'.l i (inK _ (bar D.g₀ z).φ) = -y z := by
  have c := L.isConj
  rw [lev, Set.empty_union] at hT
  have ps := System.isPrimeSet_biUnion (K := L.K.toSubgroup) Marked.w (both D.g₀ Z)
  set X := ⋃ q ∈ both D.g₀ Z, q.w.prime L.K
  have sub : ∀ z ∈ Z, z.w.prime L.K ⊆ X := fun z hz _ h => Set.mem_biUnion (x := z) (mem_both.2 ⟨z, hz, .inl rfl⟩) h
  have good : ∀ w ∈ X, D.Good w ∧ w.IsDeep L.K := fun w hw => by
    obtain ⟨q, hq, m⟩ := Set.mem_iUnion₂.1 hw
    have : q ∈ 𝒯.Lines := by obtain ⟨z, hz, rfl | rfl⟩ := mem_both.1 hq; exacts [(hZ.mem _ hz).1, (hZ.mem _ hz).2.1]
    exact ⟨𝒯.line_good this w m, m.elim fun g h => h.2 ▸ this.1.deep.smul h.1⟩
  have conj : ∀ w ∈ X, D.g₀ • w ∈ X := fun w hw => by
    obtain ⟨q, hq, g, hg, rfl⟩ := Set.mem_iUnion₂.1 hw
    suffices D.g₀ • q.w ∈ X by simpa [mul_smul] using ps.stable _ ((c.conj g).2 hg) _ this
    obtain ⟨z, hz, rfl | rfl⟩ := mem_both.1 hq
    · exact Set.mem_biUnion (x := bar D.g₀ q) (mem_both.2 ⟨q, hz, .inr rfl⟩) (Place.mem_prime_self ..)
    · exact sub z hz ⟨_, c.sq, mul_smul ..⟩
  have split : ∀ w ∈ X, w.D ≤ L.K.toSubgroup := fun w hw x hx => by
    obtain ⟨q, hq, g, hg, rfl⟩ := Set.mem_iUnion₂.1 hw
    have : q.w.D ≤ L.K.toSubgroup := by
      obtain ⟨z, hz, rfl | rfl⟩ := mem_both.1 hq
      · exact (hZ.mem _ hz).2.2.1
      · exact fun x hx => by simpa [mul_assoc] using (c.conj _).2 ((hZ.mem _ hz).2.2.1 (Place.mem_D_smul.1 hx))
    exact (mul_mem_cancel_left (inv_mem hg)).1 ((mul_mem_cancel_right hg).1 (this (Place.mem_D_smul.1 hx)))
  have anti : ∀ {l}, c.Anti l → ∀ g g' : L.G, (g' : 𝔾 p) = D.g₀ * g * D.g₀⁻¹ → l g' = -l g :=
    fun h g g' e => (Subtype.ext e : g' = c.θ g) ▸ h g
  obtain ⟨u, hu, au, nu⟩ := (hQ.exists_star c ps hT conj (fun w h => (good w h).2) fun w hw ⟨g, hg, e⟩ =>
    smul_ne_bar (q := ⟨w, 1, 1⟩) c.not_mem (split w hw) hg e).2
  obtain ⟨𝒯₂, e₂, s₂, i, -, rfl⟩ := 𝒯₁.exists_addCoord (Tame.mono s hu) (anti au)
  have m := 𝒯₂.modulus
  obtain ⟨𝒯₃, e₃, s₃⟩ := 𝒯₂.exists_addPrimes (Q := X) ⟨m.level.union ps, m.R_subset.trans Set.subset_union_left,
    fun w h => h.1.elim (fun a => m.good w ⟨a, h.2⟩) (good w), fun w => Or.imp (m.conj w) (conj w),
    fun w h => h.elim (m.split w) fun h => inf_le_left.trans ((split w h).trans L.le)⟩
    fun w hw => ⟨i, Tame.mono (s₂ ▸ s) hu, by obtain ⟨g, a, b⟩ := nu w hw; exact ⟨g, a, by simp [b]⟩⟩
  rw [s₂] at s₃
  have deep := fun z : Z => (hZ.mem z z.2).1.1.toIsDeep
  obtain ⟨l, hl, al, vl, -⟩ := hQ.exists_tame_anti (S := 𝒯₃.S) c (fun z : Z => z.1) deep
    (fun z => hT (sub z z.2 (Place.mem_prime_self ..))) (fun a b k _ e => Subtype.ext (hZ.inj a a.2 b b.2 (by simp [← e])))
    (fun a b k hk e => by
      obtain rfl : a = b := Subtype.ext (hZ.inj a a.2 b b.2 (by simpa using congrArg Place.char e))
      exact smul_ne_bar c.not_mem (hZ.mem a a.2).2.2.1 hk e)
    1 (fun z => y z) (s₃ ▸ s.trans Set.subset_union_left) (fun z _ => s₃ ▸ (sub z z.2).trans Set.subset_union_right)
    fun w => (Tori.conj_iff c 𝒯₃.modulus.level.stable 𝒯₃.modulus.conj w).1
  obtain ⟨𝒯₄, e₄, s₄, i, hi, rfl⟩ := 𝒯₃.exists_addCoord hl (anti al)
  refine ⟨𝒯₄, (e₂.trans e₃).trans e₄, s₄.trans s₃, i, (e₂.trans e₃).le.k.trans hi, fun q hq => ?_, fun z hz =>
    ⟨(vl ⟨z, hz⟩).2, (al.bar hl.1 (deep ⟨z, hz⟩)).2.trans (congrArg _ (vl ⟨z, hz⟩).2)⟩⟩
  obtain ⟨z, hz, rfl | rfl⟩ := mem_both.1 hq
  exacts [(vl ⟨q, hz⟩).1, (al.bar hl.1 (deep ⟨z, hz⟩)).1.trans (vl ⟨z, hz⟩).1]

end Task
open Task

theorem task [IsLocalRing R] {𝒯 : Torus Y L} {χ η : L.G →* Rˣ} {f : Y.𝕋 →+* R} (tw : 𝒯.IsTwist χ η) (hf : Y.Extends f)
    (hσ : ∀ n, 0 < n → IsUnit ((χ 𝒯.σ : R) ^ n - 1)) {X : Set (Place p)} (hX : ∀ w ∈ X, w.IsFixed) {θ : Sys L.K A}
    (nr : θ.NormRel (𝒯.S ∪ X)) {j : R →+* A} (hj : ∀ a, j (algebraMap ℤ_[p] R a) = algebraMap (Qp p) A (zq a)) {u : A} (hu : u ≠ 0)
    (G : θ.IsGalois (𝒯.S ∪ X) 𝒯.Lines ((Y.rep L f).twist χ) j u)
    (line : ∀ q ∈ 𝒯.Lines, (θ.H q.w).eval 1 = 0 ∧ θ.cof q ∈ (IsUnit.submonoid R).map j) {P} (hP : Thick L.K P)
    (aux : ∀ w ∉ D.R, D.Good w → w.IsDeep L.K → (∀ φ : L.G, w.IsFrob L.K φ → P φ) → (θ.H w).eval 1 ∈ (IsUnit.submonoid R).map j)
    (hJ : Y.Probes L J) {I : Ideal R} {δ} (hI : δ ∉ I)
    (kind : (Even J.card ∧ 𝒯.Full ∧ ∀ J, Y.Probes L J → Odd J.card → θ.raw (𝒯.S ∪ X) J = 0) ∨ ∃ γ, δ = 1 - (η γ : R) ^ 2) :
    ∃ 𝒯', 𝒯.TorusEnlargement 𝒯' ∧ ∃ i : Fin 𝒯'.k, 𝒯.k ≤ i ∧ ∃ x, IsDual L.K 𝒯'.S J x ∧ ∃ r ∉ I, ∃ n : ℕ, ∀ k ≤ n,
      θ.m (lev L.K (𝒯'.S ∪ X) J) ((∏ q ∈ J, up (x q)) * up fun g => Ring.choose (𝒯'.l i g) k) = if k = n then u * j r else 0 := by
  obtain ⟨Δ, G⟩ := G
  obtain ⟨M, ℓ, e, hℓ, he, t⟩ := tw.setting hf hσ rfl
  have new : ∀ {W : Finset _}, (∀ q ∈ W, q ∈ 𝒯.Lines) → Distinct L.K W → New L.K (𝒯.S ∪ X) W := fun h d =>
    ⟨fun q a => (h q a).1, fun q a => not_or.2 ⟨(h q a).2.1, mt (hX _) (h q a).1.moving⟩, d⟩
  have chart : ∀ {W : Finset _}, (∀ q ∈ W, q ∈ 𝒯.Lines) → Distinct L.K W → ∃ Q, AuxSet L.K D.g₀ P (lev L.K (𝒯.S ∪ X) W) Q ∧
      (∃ 𝒯', 𝒯.TorusEnlargement 𝒯' ∧ 𝒯'.S = 𝒯.S ∪ Q) ∧ New L.K (𝒯.S ∪ X ∪ Q) W ∧ HasChart L.K Q W ∧ ∃ v, IsUnit v ∧
      ∀ J ⊆ W, (∏ q ∈ W \ J, θ.cof q) * θ.raw (𝒯.S ∪ X ∪ Q) J = u * j (v * Δ J) := by
    intro W h d
    obtain ⟨Q, hQ, mQ, dQ⟩ := 𝒯.exists_aux hP (isLevel_lev nr.level W).toIsPrimeSet
    have m : ∀ q ∈ W, q.w ∈ lev L.K (𝒯.S ∪ X) W := fun q a => add_subset_lev a (.inr (Place.mem_prime_self ..))
    have n := hQ.new (new h d) m
    have c := hQ.hasChart (new h d) m
    have lv := nr.level.union hQ.primeSet
    obtain ⟨v, hv, ev⟩ : θ.eul ((𝒯.S ∪ X ∪ Q) \ (𝒯.S ∪ X)) * ∏ q ∈ W, θ.cof q ∈ (IsUnit.submonoid R).map j := by
      obtain ⟨s, hs, e⟩ := prodPrimes_eq (lv.toIsPrimeSet.diff nr.level.stable)
      rw [Sys.eul, e]
      refine mul_mem (prod_mem fun w hw => ?_) (prod_mem fun q a => (line q (h q a)).2)
      obtain ⟨a, b⟩ := hs w hw
      have g := mQ.good w ⟨.inr (a.resolve_left b), fun k => b (nr.level.pPlaces_subset k)⟩
      exact aux w (fun k => b (.inl (𝒯.modulus.R_subset k))) g.1 g.2 (hQ.frob w (a.resolve_left b))
    refine ⟨Q, hQ, 𝒯.exists_addPrimes mQ dQ, n, c, v, hv, fun J s => ?_⟩
    rw [(G J (fun q a => h q (s a)) ((new h d).mono s subset_rfl)).1 _ lv Set.subset_union_left (n.mono s subset_rfl)
      (c.mono s Set.subset_union_right), _root_.map_mul, ev, ← Finset.prod_sdiff s]
    ring
  have ln : ∀ {J}, Y.Probes L J → ∀ q ∈ J, q ∈ 𝒯.Lines := fun h q a => 𝒯.testPrime_mem_lines (h.1 q a)
  obtain ⟨k, hk⟩ := ((G J (ln hJ) (new (ln hJ) hJ.2)).2 M ℓ e hℓ he t.one).1
  obtain ⟨Z, y, hZ, hy⟩ := exists_form t hk (Ln' := 𝒯.Lines) (fun _ a => a.1) (ln hJ) hJ.2
    (fun J a b => ((G J a (new a b)).2 M ℓ e hℓ he t.one).2) hI fun odd => by
      obtain ⟨ev, full, zero⟩ | ⟨γ, rfl⟩ := kind
      swap; · exact tw.delta hf rfl γ
      obtain ⟨W, ⟨hW, cW⟩, uW⟩ := t.exists_unit hk (fun n W => Y.Probes L W ∧ W.card = J.card + n) ⟨hJ, rfl⟩
        fun n W h x hx => ((𝒯.frequently_isProbe_near hx).and_eventually (near_le_fresh (fresh_ne W))).mono fun q a =>
          ⟨⟨(Finset.forall_mem_insert ..).2 ⟨a.1, h.1.1⟩, by simpa using h.1.2.union (.singleton q) (by simpa using a.2)⟩,
            by rw [Finset.card_insert_of_notMem fun m => a.2 q m rfl, h.2, add_assoc]⟩
      obtain ⟨Q, hQ, -, n, -, v, hv, e⟩ := chart (ln hW) hW.2
      obtain ⟨x, hx⟩ := full W hW
      have := e W subset_rfl
      rw [nr.kuriharaNumber_eq_eulerFactor_mul (nr.level.union hQ.primeSet) Set.subset_union_left n (fun q a => (line q (ln hW q a)).1)
        (hx.mono subset_rfl Set.subset_union_left), zero W hW (cW ▸ ev.add_odd odd), mul_zero, mul_zero] at this
      exact (hu (((hv.mul uW).map j).mul_left_eq_zero.1 this.symm)).elim
  have dis : Disjoint J (both D.g₀ Z) := Finset.disjoint_left.2 fun q a b => hZ.ne q b q a rfl
  have lW : ∀ q ∈ J ∪ both D.g₀ Z, q ∈ 𝒯.Lines := Finset.forall_mem_union.2 ⟨ln hJ, fun q hq => by
    obtain ⟨z, hz, rfl | rfl⟩ := mem_both.1 hq; exacts [(hZ.mem _ hz).1, (hZ.mem _ hz).2.1]⟩
  obtain ⟨Q, hQ, ⟨𝒯₁, e₁, s₁⟩, n, c, v, hv, ev⟩ := chart lW (hJ.2.union (fun a ha b hb g hg e => by
    obtain ⟨z, hz, ha⟩ := mem_both.1 ha
    obtain ⟨z', hz', hb⟩ := mem_both.1 hb
    obtain rfl : z = z' := hZ.inj z hz z' hz' (by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simpa using congrArg Place.char e)
    exact Distinct.pair L.isConj.not_mem (hZ.mem z hz).2.2.1 a (by simpa) b (by simpa) g hg e) hZ.ne)
  obtain ⟨𝒯', e', s', i, hi, lτ, lφ⟩ := exists_torus hZ hQ (lev_mono (Set.empty_subset _) Finset.subset_union_right) 𝒯₁
    (s₁ ▸ Set.subset_union_right) y
  obtain ⟨x, hx⟩ := c.x
  have hr := hy (fun q => 𝒯'.l i (inK _ q.φ)) lφ
  generalize both D.g₀ Z = W at *
  have lv : lev L.K (𝒯'.S ∪ X) J = lev L.K (lev L.K (𝒯.S ∪ X ∪ Q) J) W := by simp only [s', s₁, lev]; ac_rfl
  refine ⟨𝒯', e₁.trans e', i, e₁.le.k.trans hi, x, hx.mono Finset.subset_union_left
    (.trans (s₁ ▸ Set.subset_union_right) e'.le.S), _, mt (I.unit_mul_mem_iff_mem hv).1 hr, W.card, fun k =>
    choose_of_moment _ _ _ fun k hk => ?_⟩
  have nQ := nr.mono (nr.level.union hQ.primeSet) Set.subset_union_left
  have hx := hx.mono subset_rfl (Set.subset_union_right (s := 𝒯.S ∪ X))
  rw [lv, (nQ.lev J).moment (n.lev dis) (fun q a => (line q (lW q (by simp [a]))).1)
    (Flat.mono (hx.prod_mem Finset.subset_union_left) Finset.subset_union_right subset_rfl)
    (hx.mono Finset.subset_union_right subset_lev) (c.mono Finset.subset_union_right (Set.subset_union_right.trans subset_lev))
    (lv ▸ Tame.mono (Set.subset_union_left.trans subset_lev) (e'.le.tame i hi)) (a := 1) (b := fun q => 𝒯'.l i (inK _ q.φ))
    (fun q a => ⟨lτ q a, rfl⟩) hk]
  congr 2
  rw [form, Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  have hI := Finset.mem_powerset.1 hI
  have s : J ∪ I ⊆ J ∪ W := Finset.union_subset_union_right hI
  have := ev _ s
  rw [nQ.kuriharaNumber_eq_moment (n.mono s subset_rfl) (fun q a => (line q (lW q (s a))).1) (hx.mono s subset_rfl),
    Finset.prod_union (dis.mono_right hI), ← lev_lev, show (J ∪ W) \ (J ∪ I) = W \ I by
      ext q; have := fun h : q ∈ J => Finset.disjoint_left.1 dis h; simp only [Finset.mem_sdiff, Finset.mem_union]; clear * - this; tauto] at this
  simp only [Pi.one_apply, _root_.map_one, Finset.prod_const_one, Algebra.smul_def, Finset.prod_mul_distrib, one_mul,
    mul_assoc, this, _root_.map_mul, map_prod, _root_.map_neg, hj]
  ring

end ArtinSoluble.D
