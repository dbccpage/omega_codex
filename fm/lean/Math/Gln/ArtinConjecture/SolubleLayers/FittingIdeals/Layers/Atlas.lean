import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Layers.ChartsAndRanks
import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.LocalCompletion

set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinSoluble.R.Layers
open Bundle Setting Layer

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {A Ab : Type} [CommRing A] [CommRing Ab] [IsDomain Ab]
variable {r : Reduction A Ab} {y : PrimeSpectrum Ab} {L B : D.Layer} {Q Q' : Finset D.Probe}

variable (D r) in
structure Site where
  Al : Set (Place p)
  Al₀ : Set (Place p)
  simple : D.Probe → Prop
  allowed : Cube.Allowed D Al
  allowed₀ : Cube.Allowed D Al₀
  all : ∀ {L B : D.Layer} {Q}, L ≤ B → L.Splits Q → L ∈ Cube.layers B Q Al₀
  dvd : r.u ∣ p

variable (y B Q) in
structure Atlas (s : Site D r) (F : Bundle.Family (r.O ⊥) D.Probe (Layer.sub (D := D)))
    (Z : D.Probe ⊕ D.Probe → D.GK → Prop) : Prop where
  isAnticyclotomic : B.IsAnticyclotomic₂
  shape : Shape B.sub Q Z
  mono : ∀ {L L' : D.Layer} {Q'}, L ≤ L' → L.Safe → L.Splits Q' → F.mod L' Q' ≤ F.mod L Q'
  bot : ∀ {L : D.Layer} {Q'}, ¬ (L.Safe ∧ L.Splits Q') → F.mod L Q' = ⊥
  chart₀ : ∀ {L : D.Layer} {Q'}, Q ⊆ Q' → L ≤ B → L.Splits Q' → L.Safe → F.ChartAt (.id _) L Q Q' Z
  chart : ∀ {L : D.Layer} {Q'}, Q ⊆ Q' → (∀ q ∈ Q', s.simple q) → L ∈ Cube.layers B Q' s.Al → L.Safe →
    F.ChartAt (r.spec (bot_le : ⊥ ≤ y)).toRingHom L Q Q' Z

theorem mem_layers_subset {Al} (h : L ∈ Cube.layers B Q' Al) (hQ : Q ⊆ Q') : L ∈ Cube.layers B Q Al :=
  ⟨h.1, splits_of_le h.2.1 le_rfl hQ, h.2.2⟩

theorem approx (m : ℕ) (z : r.O y) : ∃ t ∈ (y.asIdeal.comap r.π).primeCompl, ∃ a,
    algebraMap A (r.O y) r.u ^ m ∣ algebraMap A _ a - algebraMap A _ t * z := by
  obtain ⟨a, t, ht, h⟩ := r.approx y m z
  exact ⟨t, ht, a, by rwa [mul_comm, dvd_sub_comm]⟩

namespace Atlas

variable {s : Site D r} {F F' : Bundle.Family (r.O ⊥) D.Probe (Layer.sub (D := D))}
  {Z Z' : D.Probe ⊕ D.Probe → D.GK → Prop} (h : Atlas y B Q s F Z)
include h

theorem safe : B.Safe := by simpa using safe_inf (L := ⊤) (fun g hg => ⟨g, hg, rfl, rfl⟩) h.isAnticyclotomic

theorem rigid₀ (hQ : Q ⊆ Q') (hs : B.Splits Q') (c : r.O ⊥) :
    ∀ x ∈ ⨆ L, F.mod L Q', (∀ i g, Z i g → c ∣ x i g) → ∀ i g, c ∣ x i g := by
  refine Family.rigid₀ (Ideal.span {r.uO ⊥})
    (Ideal.mem_span_singleton.2 (by simpa using map_dvd (algebraMap A (r.O ⊥)) s.dvd)) h.shape
    (fun L hL _ x => hL.1 x) (Cube.hasCubes s.allowed₀ h.safe hs _ _) (fun L hL => h.chart₀ hQ hL.1 hL.2.1)
    (fun L l1 l2 K k1 k2 => ?_) (fun L => ?_) c
  · exact ⟨L ⊔ K, Cube.sup_mem_layers l1 k1,
      fun g hg => (l2 g hg).imp fun _ x => ⟨(le_sup_left : L ≤ L ⊔ K) x.1, x.2⟩,
      (Subgroup.subgroupOf_sup (A := L.U.toSubgroup) (A' := K.U.toSubgroup) L.le_K K.le_K).le,
      h.mono le_sup_left l2 l1.2.1, h.mono le_sup_right k2 k1.2.1⟩
  · by_cases hL : L.Safe ∧ L.Splits Q'
    · have a : (L ⊓ B).Splits Q' := ⟨hs.1, fun q hq _ hg => ⟨hL.2.2 q hq hg, hs.2 q hq hg⟩⟩
      have b := safe_inf hL.1 h.isAnticyclotomic
      exact ⟨L ⊓ B, s.all inf_le_right a, b, h.mono inf_le_left b a⟩
    · exact ⟨B, Cube.self_mem_layers hs, h.safe, (h.bot hL).le.trans bot_le⟩

theorem rigid (hQ : Q ⊆ Q') (hs : B.Splits Q') : (F.bundle r.u).Rigid Q' Z :=
  Family.rigid (r.pow_dvd_algebraMap_iff' ⊥) (h.rigid₀ hQ hs)

theorem mem_lat_iff (hle : L ≤ B) (hs : L.Splits Q) (hL : L.Safe) {m : ℕ} {w}
    (hw : IsFn L.sub (Q.disjSum Q) w) : w ∈ (F.bundle r.u).lat Q m ↔
    ∃ x ∈ F.mod L Q, ∀ i g, r.uO ⊥ ^ m ∣ algebraMap A _ (w i g) - x i g :=
  Family.mem_lat_iff (h.chart₀ subset_rfl hle hs hL) (h.rigid₀ subset_rfl (splits_of_le hs hle subset_rfl)) hw

theorem splitOn (hq : ∀ q ∈ Q, s.simple q) (hL : L ∈ Cube.layers B Q s.Al) :
    (F.bundle r.u).SplitOn B.sub L.sub Q (y.asIdeal.comap r.π).primeCompl := by
  have hs := splits_of_le hL.2.1 hL.1 subset_rfl
  exact (h.rigid subset_rfl hs).splitOn h.shape (fun _ x => hL.1 x)
    (Family.reached_lat s.dvd (r.spec bot_le) (r.spec_injective _) approx
      (fun _ => Cube.hasCubes s.allowed h.safe hs _ _) (fun _ => h.chart subset_rfl hq) hL)

theorem enlargeOn (hQ : Q ⊆ Q') (hq : ∀ q ∈ Q', s.simple q) (hL : L ∈ Cube.layers B Q' s.Al) :
    (F.bundle r.u).EnlargeOn L.sub Q Q' (y.asIdeal.comap r.π).primeCompl := by
  have hs := splits_of_le hL.2.1 hL.1 subset_rfl
  exact (h.rigid subset_rfl (splits_of_le hs le_rfl hQ)).enlargeOn (h.rigid hQ hs) h.shape hQ (fun _ x => hL.1 x)
    (h.splitOn (fun q x => hq q (hQ x)) (mem_layers_subset hL hQ))
    (fun m t ht w => Family.saturated (r.isUnit_algebraMap ⊥ fun x => ht ((bot_le : ⊥ ≤ y) x)))
    (Family.reached_lat s.dvd (r.spec bot_le) (r.spec_injective _) approx
      (fun _ => Cube.hasCubes s.allowed h.safe hs _ _) (fun _ => h.chart hQ hq) hL)
    (Family.reached_both s.dvd (r.spec bot_le) (r.spec_injective _) approx
      (fun _ => Cube.hasCubes s.allowed h.safe hs _ _) (fun _ => h.chart hQ hq) hL)

theorem sec_eq (hq : ∀ q ∈ Q, s.simple q) (hl : L ∈ Cube.layers B Q s.Al) (hL : L.Safe) {S : Type} [CommRing S]
    [Algebra A S] (φ : r.O y →+* S) (hφ : ∀ a, φ (algebraMap A _ a) = algebraMap A S a) {m : ℕ}
    (hu : algebraMap A S r.u ^ m = 0) : (F.bundle r.u).sec S L.sub Q S =
      .span S (Bundle.push φ '' F.intg (r.spec (bot_le : ⊥ ≤ y)).toRingHom L Q) := by
  refine le_antisymm (fun v hv => ?_) (Submodule.span_le.2 ?_)
  · change Mem _ _ _ _ at hv
    induction hv with
    | zero => exact zero_mem _
    | add _ _ a b => exact add_mem a b
    | @tens k w a h1 h2 h3 =>
      obtain ⟨x, x1, x2⟩ := (h.chart subset_rfl hq hl hL).surj _ (h2.push (map_zero (algebraMap A (r.O y))))
      obtain ⟨z, z1, z2⟩ := h1
      have e : tens w a = a • Bundle.push φ x := funext₂ fun i g => by
        have := h.rigid₀ subset_rfl (splits_of_le hl.2.1 hl.1 subset_rfl) (r.uO ⊥ ^ k) _
          (sub_mem (Submodule.mem_iSup_of_mem L x1) z1) (fun i g z => by simpa [x2 i g z] using z2 i g) i g
        obtain ⟨c, hc⟩ := (r.pow_dvd_spec_iff (bot_le : ⊥ ≤ y) k (algebraMap A _ (w i g) - x i g)).1
          (by simpa using dvd_sub (z2 i g) this)
        have hc := congrArg φ hc
        simp only [map_sub, map_mul, map_pow, hφ, Algebra.smul_def] at hc h3
        change w i g • a = a * φ (x i g)
        rw [Algebra.smul_def]
        linear_combination a * hc + φ c * h3
      exact e ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, x1, rfl⟩)
  · rintro _ ⟨x, hx, rfl⟩
    have xf := Family.isFn_of_mem_intg (r.spec_injective _) hx
    obtain ⟨t, ht, w, w1, -⟩ := Family.exists_approx (Z := fun _ _ => False) (v := 0) (approx (r := r) (y := y) m) xf
      (by simp)
    have w2 : ∀ i g, r.uO y ^ m ∣ algebraMap A _ (L.ofFin Q (L.toFin Q w) i g) - algebraMap A _ t * x i g := by
      rw [← ofFin_toFin xf]
      rintro (q | q) g <;> by_cases hq : q ∈ Q <;> simp [ofFin, hq, w1]
    obtain ⟨c, hc⟩ := ((r.isUnit_algebraMap y ht).map φ).exists_left_inv
    have e : Bundle.push φ x = tens (L.ofFin Q (L.toFin Q w)) c := funext₂ fun i g => by
      have := map_dvd φ (w2 i g)
      simp only [map_sub, map_mul, map_pow, hφ, hu, zero_dvd_iff] at this hc
      rw [tens_apply, push_apply, Algebra.smul_def]
      linear_combination -c * this - φ (x i g) * hc
    rw [e]
    refine Mem.tens (m := m) ⟨_, Submodule.mem_iSup_of_mem L ((F.mod L Q).smul_mem (algebraMap A _ t) hx),
      fun i g => ?_⟩ (isFn_ofFin _) (by simp [Algebra.smul_def, hu])
    simpa [Algebra.smul_def] using map_dvd (r.spec (bot_le : ⊥ ≤ y)) (w2 i g)

theorem sum (h' : Atlas y B Q s F' Z') {κ : Type} [Fintype κ] [DecidableEq κ]
    (hκ : Fintype.card (B.Places Q) + B.r ≤ Fintype.card κ) (a : κ → (D.Probe ⊕ D.Probe) × D.GK)
    (x x' : κ → D.Probe ⊕ D.Probe → D.GK → r.O y) (hx : ∀ j, Bundle.push (r.spec bot_le) (x j) ∈ F.mod B Q)
    (hx' : ∀ j, Bundle.push (r.spec bot_le) (x' j) ∈ F'.mod B Q)
    (hxa : ∀ j k, (x j + x' j) (a k).1 (a k).2 = if j = k then 1 else 0)
    (rank : ∀ {L : D.Layer} {Q'}, Q ⊆ Q' → L ≤ B → L.Splits Q' → L.Safe →
      Module.rank (r.O ⊥) ((F.sum F').mod L Q') ≤ (Fintype.card (L.Places Q') + L.r : ℕ)) :
    Atlas y B Q s (F.sum F') (Family.sumChartCoordinates B.sub Q a) := by
  simp only [card_add_r] at hκ rank
  have hp : ∀ y, (p : r.O y) ∈ IsLocalRing.maximalIdeal _ := fun y =>
    Ideal.mem_of_dvd _ (by simpa using map_dvd (algebraMap A (r.O y)) s.dvd) (r.uO_mem_maximalIdeal y)
  have hP : ∀ L : D.Layer, ∀ g ∈ B.sub, ∃ n, g ^ p ^ n ∈ L.sub := fun L g hg =>
    (Cube.layer_pow L).imp fun _ x => x g (B.le_Kω hg)
  have c := Family.chart_sum (F := F) (F' := F') (B := B) (f := (r.spec (bot_le : ⊥ ≤ y)).toRingHom) (hp y)
    (r.spec_injective _) h.shape h'.shape hκ a (fun j => x j + x' j)
    (fun j => Submodule.add_mem_sup (hx j) (hx' j)) hxa
  have c₀ := Family.chart_sum (F := F) (F' := F') (B := B) (f := .id _) (hp ⊥) Function.injective_id h.shape
    h'.shape hκ a (fun j => Bundle.push (r.spec bot_le) (x j) + Bundle.push (r.spec bot_le) (x' j))
    (fun j => Submodule.add_mem_sup (hx j) (hx' j)) fun j k => by
      simpa using congrArg (r.spec (bot_le : ⊥ ≤ y)) (hxa j k)
  refine ⟨h.isAnticyclotomic, c.1, fun a b c => sup_le_sup (h.mono a b c) (h'.mono a b c),
    fun a => sup_eq_bot_iff.2 ⟨h.bot a, h'.bot a⟩, fun {L Q'} hQ hle hs hL => ?_, fun {L Q'} hQ hq hl hL => ?_⟩
  · have s0 := splits_of_le hs le_rfl hQ
    exact c₀.2 L Q' hQ (fun _ x => hle x) (hP L) (h.mono hle hL s0) (h'.mono hle hL s0)
      (h.chart₀ subset_rfl hle s0 hL) (h'.chart₀ subset_rfl hle s0 hL) (h.chart₀ hQ hle hs hL)
      (h'.chart₀ hQ hle hs hL) (rank hQ hle hs hL)
  · have l0 := mem_layers_subset hl hQ
    have q0 := fun q x => hq q (hQ x)
    exact c.2 L Q' hQ (fun _ x => hl.1 x) (hP L) (h.mono hl.1 hL l0.2.1) (h'.mono hl.1 hL l0.2.1)
      (h.chart subset_rfl q0 l0 hL) (h'.chart subset_rfl q0 l0 hL) (h.chart hQ hq hl hL)
      (h'.chart hQ hq hl hL) (rank hQ hl.1 hl.2.1 hL)

end Atlas
end ArtinSoluble.R.Layers
