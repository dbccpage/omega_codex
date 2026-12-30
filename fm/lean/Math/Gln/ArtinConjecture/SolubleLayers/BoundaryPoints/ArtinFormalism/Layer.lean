import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.ArtinFormalism.NormRelations
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Flat
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Weights
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.GoodPrimes
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Layers.RegularElements
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Local.LocalGroups
noncomputable section
namespace ArtinSoluble.D.Artin
open Lines
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {D : Fields p} {Y : Data D} {L L' : D.TotallyRealLayer} {J B B' W : Finset (Marked p)} {q z : Marked p}
  {A R : Type} [CommRing A] [Algebra (Qp p) A] [CommRing R] {𝒯 : Torus Y L}

theorem φ_conj (hz : Y.IsTestPrime z) (hq : Y.IsTestPrime q) (δ : 𝔾 p) (e : δ • z.w = q.w) : δ * z.φ * δ⁻¹ = q.φ := by
  obtain ⟨x, -, fx, ex⟩ := hz.frob
  obtain ⟨y, ⟨γ, -, n, hn, r⟩, fy, ey⟩ := hq.frob
  have hy : eps p y = -1 := by
    obtain ⟨n, -, rfl⟩ := hn.2
    have := (D.low.mem_of_Ω n.2 (D.Ω_fixed _ hn.1)).2
    simp [r, this, D.eps_g₀]
  rw [← Place.isFrob_top] at fx fy
  have m := hq.std.moving
  obtain ⟨i, hi, ei⟩ : ∃ i ∈ q.w.I, δ * x * δ⁻¹ = y * i := ⟨_, (fy.isFrob_iff.1 (e ▸ fx.smul (g := δ) trivial)).1, by group⟩
  have e1 := Place.eps_eq_one_of_mem_I m.not_mem_pPlaces hi
  have h1 := (Place.conj_mem_I_smul (g := y⁻¹)).2 hi
  rw [show y⁻¹ • q.w = q.w from inv_mem (x := y) fy.mem_D] at h1
  have t1 : q.w.tame 1 = 0 := by simpa using q.w.tame_mul 1 1
  have := m.tame_injOn (mul_mem h1 hi) (one_mem q.w.I) (by rw [Place.tame_mul, Place.tame_conj _ _ e1]; simp [hy, e1, t1])
  rw [ex, ← conj_mul, ei, ey, ← mul_one (y * y), ← this]; group

theorem exists_fibre (h : L.Abelian L') (hq : Y.Probes L {q}) : ∃ F, Y.Above L L' {q} F ∧ q ∈ F := by
  obtain ⟨F, a⟩ := hq.exists_above h
  obtain ⟨z, hz, k, hk, e⟩ := (mem_lev.1 ((a.eq ∅).ge (mem_lev.2 (.inr ⟨q, by simp, 1, one_mem _, one_smul _ _⟩)))).resolve_left id
  have sep (u) (hu : u ∈ F.erase z) (g) (hg : g ∈ L'.K) (e' : g • u.w = q.w) : False :=
    Finset.ne_of_mem_erase hu (a.isTestPrimeSet₂.distinct u (Finset.mem_of_mem_erase hu) z hz _ (mul_mem hk hg) (by rw [mul_smul, e', e]))
  refine ⟨insert q (F.erase z), ⟨⟨(Finset.forall_mem_insert ..).2 ⟨hq.probe q (by simp),
    fun u hu => a.isTestPrimeSet₂.probe u (Finset.mem_of_mem_erase hu)⟩, fun u hu v hv g hg e => ?_⟩, fun T => ?_, ?_⟩, by simp⟩
  · rcases Finset.mem_insert.1 hu with hu | hu <;> rcases Finset.mem_insert.1 hv with hv | hv
    exacts [hu.trans hv.symm, (sep v hv _ (inv_mem hg) (by rw [← e, inv_smul_smul, hu])).elim, (sep u hu g hg (hv ▸ e)).elim,
      a.isTestPrimeSet₂.distinct u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv) g hg e]
  · rw [lev_insert, ← Place.prime_eq_of_mem (show z.w ∈ q.w.prime L'.K from ⟨k, hk, e⟩), ← lev_insert, Finset.insert_erase hz, a.eq]
  · rw [Finset.card_insert_of_notMem fun m => sep q m 1 (one_mem _) (one_smul _ _), Finset.card_erase_add_one hz, a.card]

theorem exists_aux (𝒯 : Torus Y L) (h : L'.F ≤ L.F) {P : L.G → Prop} (t : Thick L.K P)
    (t' : Thick L'.K fun x => P (Subgroup.inclusion (L.K_mono h) x)) {T} (hT : IsLevel L.K T) :
    ∃ Q, IsPrimeSet L.K Q ∧ (∀ w ∈ Q, w ∉ T ∧ D.Good w ∧ w.IsDeep L.K ∧ ∃ φ : L.G, w.IsFrob L.K φ ∧ P φ) ∧
      ∀ S J, (∀ q ∈ J, q.w ∈ T) → (New L.K S J → HasChart L.K Q J) ∧ (New L'.K S J → HasChart L'.K Q J) := by
  have le := L.K_mono h
  obtain ⟨Q, a, m, -⟩ := 𝒯.exists_aux t hT.1
  obtain ⟨Q', a', m', -⟩ := (𝒯.res h).exists_aux t' (hT.mono le).1
  refine ⟨Q ∪ primesOf L.K Q', a.primeSet.union (isPrimeSet_primesOf _ a'.primeSet.2), ?_, fun S J k =>
    ⟨fun n => (a.hasChart n k).mono subset_rfl Set.subset_union_left,
      fun n => (a'.hasChart n k).mono subset_rfl fun w hw => .inr ⟨w, hw, 1, one_mem _, one_smul _ _⟩⟩⟩
  rintro w (hw | ⟨w, hw, g, hg, rfl⟩)
  · exact ⟨fun k => a.not_mem k hw, (m.good w ⟨.inr hw, fun k => a.not_mem (hT.2 k) hw⟩).1, a.deep w hw, _, isFrob_frob _ w,
      a.frob w hw _ (isFrob_frob _ w)⟩
  have sp : w.Split L.K L'.K := inf_le_left.trans (a'.degree w hw)
  have dp : w.IsDeep L.K := ⟨(a'.deep w hw).1, fun x k => (a'.deep w hw).2 ⟨k.1, a'.degree w hw k.1⟩⟩
  exact ⟨a'.avoid w hw g, (D.good_smul (D.K_le_F hg.1)).2 (m'.good w ⟨.inr hw, fun k => a'.not_mem (hT.2 k) hw⟩).1, dp.smul hg,
    ⟨g, hg⟩ * Subgroup.inclusion le (frob L'.K w) * ⟨g, hg⟩⁻¹, ((sp.isFrob_iff le).1 (isFrob_frob _ w)).smul hg,
    t.conj _ _ (a'.frob w hw _ (isFrob_frob _ w))⟩

def HasEulerPolyAtTestPrimes {f : Y.𝕋 →+* A} (hf : Y.Extends f) (θ : Sys L.K A) : Prop := ∀ q, Y.IsTestPrime q →
  θ.H q.w = ((Y.ρ (inK _ (D.g₀ * D.g₀))).charpoly.map (IsLocalization.lift hf)).reverse ∧
    (θ.H q.w).eval 1 = 0 ∧ IsUnit (θ.cof q)

def AtAux (θ : Sys L.K A) (j : R →+* A) (P : L.G → Prop) : Prop :=
  ∀ w ∉ D.R, D.Good w → w.IsDeep L.K → P (frob L.K w) → (θ.H w).eval 1 ∈ (IsUnit.submonoid R).map j

variable {f : Y.𝕋 →+* A} {hf : Y.Extends f} {j : R →+* A} {P : L.G → Prop}

theorem HasEulerPolyAtTestPrimes.cof {θ : Sys L.K A} {θ' : Sys L'.K A} (h : HasEulerPolyAtTestPrimes hf θ) (h' : HasEulerPolyAtTestPrimes hf θ') (hz : Y.IsTestPrime z)
    (hq : Y.IsTestPrime q) : θ.cof z = θ'.cof q := by rw [Sys.cof, Sys.cof, (h z hz).1, (h' q hq).1]

theorem raise {θ : Sys L.K A} {S Q} (n : θ.NormRel S) (h𝒯 : 𝒯.Full) (s : 𝒯.S ⊆ S) (line : HasEulerPolyAtTestPrimes hf θ) (aux : AtAux θ j P)
    (hQ : IsPrimeSet L.K Q) (h : ∀ w ∈ Q, D.Good w ∧ w.IsDeep L.K ∧ P (frob L.K w)) :
    ∃ u : Rˣ, ∀ J, Y.Probes L J → New L.K (S ∪ Q) J → θ.raw (S ∪ Q) J = j u * θ.raw S J := by
  obtain ⟨_, ⟨u, rfl⟩, e⟩ : θ.eul ((S ∪ Q) \ S) ∈ (IsUnit.submonoid R).map j := by
    obtain ⟨t, ht, e⟩ := prodPrimes_eq (hQ.diff n.level.stable)
    rw [Set.union_diff_left, Sys.eul, e]
    exact prod_mem fun w hw => let ⟨a, b, c⟩ := h w (ht w hw).1; aux w (fun k => (ht w hw).2 (s (𝒯.modulus.R_subset k))) a b c
  refine ⟨u, fun J hJ k => ?_⟩
  obtain ⟨x, hx⟩ := h𝒯 J hJ
  rw [e]
  exact n.kuriharaNumber_eq_eulerFactor_mul (n.level.union hQ) Set.subset_union_left k (fun q m => (line q (hJ.probe q m)).2.1) (hx.mono subset_rfl s)

theorem layer {θ : (L.G →* (Qp p)ˣ) → Sys L.K A} {θ' : Sys L'.K A} (h : L.Abelian L') (h𝒯 : 𝒯.Full) (h𝒯' : (𝒯.res h.1).Full)
    (hB : Y.Above L L' B B') (hW : ∀ q ∈ W, Y.Probes L (insert q B) ∧ q ∉ B)
    (norm : ∀ η, L.IsReal η → (θ η).NormRel (𝒯.S ∪ L.ram η)) (norm' : θ'.NormRel (𝒯.res h.1).S)
    (line : ∀ η, L.IsReal η → HasEulerPolyAtTestPrimes hf (θ η)) (line' : HasEulerPolyAtTestPrimes hf θ')
    (aux : ∀ η, L.IsReal η → AtAux (θ η) j P) (aux' : AtAux θ' j fun x => P (Subgroup.inclusion (L.K_mono h.1) x))
    (t : Thick L.K P) (t' : Thick L'.K fun x => P (Subgroup.inclusion (L.K_mono h.1) x))
    (pow : ∀ x (n : ℕ), n ≠ 0 → ∀ y ∈ inertiaOff L.K.toSubgroup 𝒯.S, P x → P (x ^ n * y))
    (int : ∀ a : ℤ_[p]ˣ, ∃ u : Rˣ, j u = zA A (a : ℤ_[p])) (odd : Y.Probes L B → (θ 1).raw 𝒯.S B = 0)
    (artin : ∀ T, IsLevel L.K T → 𝒯.S ⊆ T → ∀ l ∈ Tame L.K T,
      θ'.arc T (l ∘ Subgroup.inclusion (L.K_mono h.1)) = ∏ᶠ η ∈ L.chars L', (θ η).arc (T ∪ L.ram η) l)
    (inv : ∀ T, IsLevel L.K T → 𝒯.S ⊆ T → ∀ γ ∈ L.K, ∀ c : L'.G → L'.G, (∀ g, (c g : 𝔾 p) = γ * g * γ⁻¹) →
      ∀ F ∈ Fn (Tame L'.K T), θ'.m T (F ∘ c) = θ'.m T F) :
    ∃ u : Rˣ, ∀ q ∈ W, (L'.K.toSubgroup.relIndex L.K : A) * θ'.raw 𝒯.S (insert q B') =
      j u * (θ 1).raw 𝒯.S (insert q B) * ∏ᶠ η ∈ L.chars L' \ {1}, (θ η).raw (𝒯.S ∪ L.ram η) B := by
  have := Classical.decEq (L.G →* (Qp p)ˣ)
  have le := L.K_mono h.1
  obtain ⟨E, hE⟩ := h.finite.exists_finset_coe
  have real {η} (k : η ∈ E) := h.isReal (hE.le k)
  have cE : E.card = L'.K.toSubgroup.relIndex L.K := by rw [← h.ncard, ← hE, Set.ncard_coe_finset]
  obtain ⟨Q, hQ, gd, chart⟩ := exists_aux 𝒯 h.1 t t' (isLevel_lev 𝒯.modulus.level (W ∪ B))
  have fr (K : LimitField p) (k : K.toSubgroup ≤ L.K.toSubgroup) (w) (hw : w ∈ Q) :
      D.Good w ∧ w.IsDeep K ∧ P (Subgroup.inclusion k (frob K w)) := by
    obtain ⟨a, b, c, φ, d, e⟩ := gd w hw
    refine ⟨b, c.mono k, ?_⟩
    simpa only [mul_inv_cancel_left] using pow φ _ (Nat.div_pos (Nat.le_of_dvd (Place.resDeg_pos K w) (w.resDeg_dvd k))
      (Place.resDeg_pos L.K w)).ne' ((φ ^ (w.resDeg K / w.resDeg L.K))⁻¹ * Subgroup.inclusion k (frob K w))
      ⟨w, fun m => a (subset_lev m), (d.of_le (isFrob_frob K w) k).1⟩ e
  choose! u hu using fun η r => raise (norm η r) h𝒯 Set.subset_union_left (line η r) (aux η r) hQ (fr L.K le_rfl)
  simp only [Set.union_right_comm 𝒯.S (L.ram _) Q] at hu
  obtain ⟨u', hu'⟩ := raise (S := 𝒯.S) norm' h𝒯' subset_rfl line' aux' (hQ.mono le) (fr L'.K le)
  have : ∀ z ∈ B', ∃ γ, γ ∈ L.K ∧ ∃ w ∈ B, γ • z.w = w.w := fun z hz => let ⟨w, a, γ, b, c⟩ := down hB.eq hz; ⟨γ, b, w, a, c⟩
  choose! γ hγ using this
  obtain ⟨ε, hε⟩ := int (∏ z ∈ B', eps p (γ z))
  refine ⟨(ε * u')⁻¹ * (u 1 * ∏ η ∈ E.erase 1, u η), fun q hq => ?_⟩
  obtain ⟨pr, qB⟩ := hW q hq
  have mq := Finset.mem_insert_self q B
  have sB := Finset.subset_insert q B
  obtain ⟨F, hF, qF⟩ := exists_fibre h (pr.mono (Finset.singleton_subset_iff.2 mq))
  have sep (u) (hu : u ∈ F) (v) (hv : v ∈ B') (g) (hg : g ∈ L'.K) (e : g • u.w = v.w) : False := by
    obtain ⟨a, ha, e1⟩ : ∃ a ∈ L.K, a • u.w = q.w := by simpa using down hF.eq hu
    obtain ⟨w, hw, b, hb, e2⟩ := down hB.eq hv
    exact qB (pr.distinct q mq w (sB hw) _ (mul_mem (mul_mem hb (le hg)) (inv_mem ha)) (by simp [mul_smul, ← e1, e, e2]) ▸ hw)
  have pr' : Y.Probes L' (F ∪ B') := ⟨Finset.forall_mem_union.2 ⟨hF.isTestPrimeSet₂.probe, hB.isTestPrimeSet₂.probe⟩, fun u hu v hv g hg e => by
    rcases Finset.mem_union.1 hu with hu | hu <;> rcases Finset.mem_union.1 hv with hv | hv
    exacts [hF.isTestPrimeSet₂.distinct u hu v hv g hg e, (sep u hu v hv g hg e).elim,
      (sep v hv u hu _ (inv_mem hg) (by rw [← e, inv_smul_smul])).elim, hB.isTestPrimeSet₂.distinct u hu v hv g hg e]⟩
  have eL (T) : lev L'.K T (F ∪ B') = lev L.K T (insert q B) := by rw [← lev_lev, hF.eq, hB.eq, lev_lev, Finset.insert_eq]
  have sub : lev L.K 𝒯.S (insert q B) ⊆ lev L.K 𝒯.S (W ∪ B) := lev_mono subset_rfl (by simp [Finset.insert_subset_iff, hq])
  have m (z) (hz : z ∈ insert q B) := sub (add_subset_lev hz (.inr (Place.mem_prime_self ..)))
  have m' (z) (hz : z ∈ F ∪ B') := sub ((eL _).le (add_subset_lev hz (.inr (Place.mem_prime_self ..))))
  have n := 𝒯.new pr
  have n' := (𝒯.res h.1).new pr'
  have lv := 𝒯.modulus.level.union hQ
  have r1 := L.isReal_one
  have rd {η} (r : L.IsReal η) : Ready (θ η) (𝒯.S ∪ Q ∪ L.ram η) (insert q B) (θ'.cof q) :=
    ⟨(norm η r).mono (lv.union r.ram.1) (Set.union_subset_union_left _ Set.subset_union_left),
      ⟨n.std, fun z hz k => k.elim (·.elim (n.not_mem z hz) fun k => (gd _ k).1 (m z hz)) fun k => (n.std z hz).moving (r.ram.2 _ k), n.distinct⟩,
      ((chart _ _ m).1 n).mono subset_rfl fun _ k => .inl (.inr k), fun z hz => (line η r z (pr.probe z hz)).2.1,
      fun z hz => (line η r).cof line' (pr.probe z hz) (pr.probe q mq)⟩
  have rd' : Ready θ' (𝒯.S ∪ Q) (F ∪ B') (θ'.cof q) := ⟨norm'.mono (lv.mono le) Set.subset_union_left,
    ⟨n'.std, fun z hz k => k.elim (n'.not_mem z hz) fun k => (gd _ k).1 (m' z hz), n'.distinct⟩,
    ((chart _ _ m').2 n').mono subset_rfl Set.subset_union_right, fun z hz => (line' z (pr'.probe z hz)).2.1,
    fun z hz => line'.cof line' (pr'.probe z hz) (pr.probe q mq)⟩
  have hu1 (J) (k : J ⊆ insert q B) := hu 1 r1 J (pr.mono k) ((rd r1).new.mono k subset_rfl)
  simp only [Fields.TotallyRealLayer.ram_one, Set.union_empty] at hu1
  have sS : 𝒯.S ⊆ lev L.K (𝒯.S ∪ Q) ({q} ∪ B) := Set.subset_union_left.trans subset_lev
  have key := core (θ := θ) (R := L.ram) (o := 1) (E := E) rd' (Finset.disjoint_left.2 fun u a b => sep u a u b 1 (one_mem _) (one_smul _ _))
    hF.eq hB.eq qF lv (fun γ a x b => by simpa using mul_mem (h.comm γ a x (le b)) b)
    (fun z hz w hw => φ_conj (pr'.probe z hz) (hw.elim (pr'.probe w) (pr.probe w))) (inv _ (isLevel_lev lv _) sS) le
    (hE.ge fun _ _ => rfl) (fun η k => rd (real k)) L.ram_one qB (line' q (pr.probe q mq)).2.2 (by simp [hF.card, cE])
    (by rw [hB.card, cE]) (by rw [hu1 B sB, odd (pr.mono sB), mul_zero])
    (fun l hl => by rw [artin _ (isLevel_lev lv _) sS l hl, ← hE, finprod_mem_coe_finset]) hγ
  have s' : insert q B' ⊆ F ∪ B' := by simp [Finset.insert_subset_iff, qF]
  rw [← Units.coe_prod, ← hε, hu' _ (pr'.mono s') (rd'.new.mono s' subset_rfl), hu1 _ subset_rfl, cE,
    Finset.prod_congr rfl fun η (k : η ∈ E.erase 1) => have r := real (Finset.mem_of_mem_erase k)
      hu η r B (pr.mono sB) ((rd r).new.mono sB subset_rfl), Finset.prod_mul_distrib] at key
  rw [← hE, ← Finset.coe_erase, finprod_mem_coe_finset]
  refine ((ε * u').isUnit.map j).mul_left_cancel ?_
  conv_rhs => rw [← mul_assoc, ← mul_assoc, ← map_mul, ← Units.val_mul, mul_inv_cancel_left]
  simp only [Units.val_mul, Units.coe_prod, map_mul, map_prod]
  linear_combination key

variable {C : Type} [NormedField C] [NormedAlgebra (Qp p) C] {Z : Zeta Y C}

theorem charpoly_line {φ : D.GK} (e : ∃ γ ∈ D.K, ∃ h ∈ Y.N, φ = γ * (h * (D.g₀ * D.g₀)) * γ⁻¹) :
    (Y.ρ φ).charpoly = (Y.ρ (inK _ (D.g₀ * D.g₀))).charpoly := by
  obtain ⟨γ, hγ, _, ⟨-, n, k, rfl⟩, e⟩ := e
  obtain ⟨γ, rfl⟩ : ∃ g : D.GK, (g : 𝔾 p) = γ := ⟨⟨γ, hγ⟩, rfl⟩
  have g₀ : D.g₀ * D.g₀ ∈ D.K.toSubgroup := D.low.le D.low.isConj.φ.2
  have : φ = γ * (n * inK _ (D.g₀ * D.g₀)) * γ⁻¹ := by rw [inK_of_mem g₀]; exact Subtype.ext e
  rw [this, map_mul, Matrix.charpoly_mul_comm, ← map_mul, inv_mul_cancel_left, map_mul, MonoidHom.mem_ker.1 k, one_mul]

theorem hasEulerPolyAtTestPrimes_of_isTwist [Algebra ℤ_[p] R] (I : Imports Z) (hf : Y.Extends f) (j : R →+* A) {χ η : L.G →* Rˣ} (h : 𝒯.IsTwist χ η)
    {θ : Sys L.K A} (hH : ∀ w, θ.H w = Z.euler L f (fun g => j (χ g)) w) : HasEulerPolyAtTestPrimes hf θ := fun q hq => by
  let _ : Algebra ℤ_[p] A := (j.comp (algebraMap ℤ_[p] R)).toAlgebra
  have ex (χ : L.G →* Rˣ) : ∃ χ' : L.G →* Aˣ, ∀ g, j (χ g) = χ' g := ⟨(Units.map j.toMonoidHom).comp χ, fun _ => rfl⟩
  obtain ⟨χ', eχ⟩ := ex χ
  obtain ⟨η', eη⟩ := ex η
  have ea (x : ℤ_[p]) : j (algebraMap _ _ x) = algebraMap _ _ x := rfl
  have tw : 𝒯.IsTwist χ' η' := ⟨fun g => by simpa only [map_mul, map_pow, eχ, eη, ea] using congrArg j (h.conj g),
    fun g a => Units.ext (by simp [← eη, h.real g a]), fun g a b => Units.ext (by simp [← eχ, h.triv g a b])⟩
  have l := tw.line hf (𝒯.testPrime_mem_lines hq)
  have a := l.1
  have b := l.2.2.1
  have c := l.2.2.2
  simp only [eχ] at hH
  rw [Sys.cof, hH, I.euler_line hf tw (𝒯.testPrime_mem_lines hq)]
  refine ⟨?_, b, c.neg⟩
  rw [MatRep.twist_apply, a, Units.val_one, one_smul, LayerAuxiliary.rep_apply L hf, ← Matrix.reverse_charpoly, MatRep.map_apply,
    Matrix.charpoly_map, charpoly_line]
  simpa only [(𝒯.testPrime_mem_lines hq).1.coe_φ] using (𝒯.testPrime_mem_lines hq).2.2.2

theorem flat_arc (h : L.Abelian L') (s : Seq Y) {T l l'}
    (e : ∀ t : Idx, (Z.sys L' Y.τ₁ (s.x t.1) ((𝒯.twist (Z.crit 𝒯 t)).comp (Subgroup.inclusion (L.K_mono h.1)))).arc T l' =
      ∏ᶠ η ∈ L.chars L', (Z.sys L Y.τ₁ (s.x t.1) (𝒯.twist (Z.crit 𝒯 t) * η)).arc (T ∪ L.ram η) l) :
    (Z.flat (𝒯.res h.1) s 1).arc T l' = ∏ᶠ η ∈ L.chars L', (Z.flat 𝒯 s η).arc (T ∪ L.ram η) l := by
  have (L) (𝒯 : Torus Y L) (η T l) : ∃ a : PowerSeries (Idx → C), (Z.flat 𝒯 s η).arc T l = a.map Lim.mk ∧ ∀ t,
      a.map (Pi.evalRingHom _ t) = .C (Z.scale L t) * (Z.sys L Y.τ₁ (s.x t.1) (𝒯.twist (Z.crit 𝒯 t) * η)).arc T l :=
    ⟨.mk fun n t => Z.scale L t * (Z.sys L Y.τ₁ (s.x t.1) (𝒯.twist (Z.crit 𝒯 t) * η)).m T (up fun g => Ring.choose (l g) n),
      by ext; simp [Sys.arc, Z.flat_m], fun t => by ext; simp [Sys.arc]⟩
  choose a h1 h2 using this
  obtain ⟨E, hE⟩ := h.finite.exists_finset_coe
  have cE : E.card = L'.K.toSubgroup.relIndex L.K := by rw [← h.ncard, ← hE, Set.ncard_coe_finset]
  have ext {a b : PowerSeries (Idx → C)} (k : ∀ t, a.map (Pi.evalRingHom _ t) = b.map (Pi.evalRingHom _ t)) : a = b := by
    ext n t; simpa using congrArg (PowerSeries.coeff n) (k t)
  simp only [← hE, finprod_mem_coe_finset, h1, ← map_prod] at e ⊢
  refine congrArg _ (ext fun t => ?_)
  simp only [map_prod, h2, Finset.prod_mul_distrib, ← e, mul_one, Finset.prod_const, ← map_pow]
  refine congrArg₂ _ (congrArg _ ?_) rfl
  rw [Zeta.scale, Zeta.scale, cE, ← Subgroup.relIndex_mul_relIndex _ _ _ (L.K_mono h.1) L.le]; ring

theorem isUnit_jet (A : Y.Jet) {a : A.A} (h : A.r a ≠ 0) : IsUnit a :=
  (IsLocalHom.of_surjective A.r.toRingHom fun x => ⟨_, A.r.commutes x⟩).1 a h.isUnit

theorem res_X (h : L'.F ≤ L.F) {τ ξ} (hξ : ξ ∈ 𝒯.X τ) : ξ ∈ (𝒯.res h).X τ := by
  refine fun g hg s hs => (ArtinSoluble.P.wt_congr (Local.isOpen_H (L := L') g) fun x hx => ?_).trans (hξ g hg s hs)
  rw [Function.comp_apply, Function.comp_apply, Local.loc_eq (L := L') hx, Local.loc_eq (L := L) (g := g) (s := x) (L.K_mono h hx)]; rfl

def Far (𝒯 : Torus Y L) (ξ : ArtinSoluble.P.Chars p (Fin 𝒯.k)) (x : L.G) : Prop :=
  ∀ m : ℕ, m ≠ 0 → (1 - (Y.rep L Y.x₀.toRingHom).twist (𝒯.twist ξ) x ^ m).det ≠ 0

theorem isRep (𝒯 : Torus Y L) (ξ) : ((Y.rep L Y.x₀.toRingHom).twist (𝒯.twist ξ)).IsRep ℤ_[p] 𝒯.S := by
  simpa using 𝒯.isRep_seed ξ L.isReal_one

theorem thick_far (𝒯 : Torus Y L) {ξ} (h : ¬ IsOfFinOrder (𝒯.twist ξ 𝒯.σ)) : Thick L.K (Far 𝒯 ξ) :=
  Thick.det (isRep 𝒯 ξ) 𝒯.modulus.level.1 (.id _) 𝒯.eps_σ (by
    rw [MatRep.twist_apply, LayerAuxiliary.rep_N L Y.extends_seed 𝒯.σ_mem]; rfl) h

theorem jet_aux (I : Imports Z) (A : Y.Jet) (τ) (𝒯 : Torus Y L) (ξ) {η} (r : L.IsReal η) :
    AtAux (Z.jet L τ A (𝒯.twist ξ * η)) (.id _) (Far 𝒯 ξ) := fun w a b c d => by
  have u : IsUnit ((Z.euler L A.x (fun g => algebraMap (Qp p) _ ((𝒯.twist ξ * η) g)) w).eval 1) := isUnit_jet A (by
    change A.r.toRingHom _ ≠ 0
    rw [← Polynomial.eval_one_map, Z.euler_map, show A.r.toRingHom.comp A.x = Y.x₀.toRingHom from RingHom.ext A.r_x]
    simp only [show ∀ x, A.r.toRingHom (algebraMap (Qp p) _ x) = x from A.r.commutes]
    obtain ⟨n, hn⟩ := r.order
    rw [I.euler_aux Y.extends_seed _ a b c]
    simpa [MatRep.twist_apply, smul_smul, mul_comm] using Thick.det_twist d (s := η (frob L.K w)) (isOfFinOrder_iff_pow_eq_one.2
      ⟨p ^ n, pow_pos (Fact.out : p.Prime).pos _, congrArg Units.val (hn _)⟩) one_ne_zero)
  refine ⟨_, u.map Algebra.TensorProduct.includeLeftRingHom, ?_⟩
  rw [RingHom.id_apply, ← Polynomial.eval_one_map, Z.euler_map]; rfl

end ArtinSoluble.D.Artin
