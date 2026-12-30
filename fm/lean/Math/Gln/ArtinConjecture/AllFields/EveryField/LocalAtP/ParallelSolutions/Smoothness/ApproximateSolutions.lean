import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Smoothness.Midpoint
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Smoothness.HomomorphismLifting
import Gln.ArtinConjecture.AllFields.GaloisPoints.FramedLifting.UnramifiedCochains
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.Smo
open ArtinSoluble Gal RankInduction₂ Function
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {H : Subgroup (𝔾 p)} {k : LimitField p} {Λ B V 𝒜 Q : Type} [CommRing Λ] [CommRing B]
  [AddCommGroup V] [Module B V] [Ring 𝒜] [Algebra Λ 𝒜] [Group Q] {π : Representation B k.toSubgroup V}

variable (D H k) in
def IsHomomorphismSubgroupPair : Prop := H = D.K.G ∧ k = D.K.K ∨ H = D.F ∧ k = D.k

theorem IsHomomorphismSubgroupPair.eq (h : IsHomomorphismSubgroupPair D H k) : k.toSubgroup = H ⊓ D.E.E := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
  exacts [(inf_of_le_left (show D.K.G ≤ D.E.E.toSubgroup from D.K.le)).symm, rfl]
theorem IsHomomorphismSubgroupPair.le (h : IsHomomorphismSubgroupPair D H k) : D.K.G ≤ k.toSubgroup := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
  exacts [le_rfl, D.K_le_k]
theorem IsHomomorphismSubgroupPair.le_F (h : IsHomomorphismSubgroupPair D H k) : k.toSubgroup ≤ D.F.toSubgroup := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
  exacts [D.K_le_F, D.k_le_F]
theorem IsHomomorphismSubgroupPair.level (h : IsHomomorphismSubgroupPair D H k) (l : D.IsLevel A.set S) : ArtinSoluble.IsLevel k S.set := (Setting.Cls.Level.isLevel ⟨S, l⟩).mono h.le_F

variable (S π) in
def NoObs : Prop := ∀ (m : ℕ) (v : Fin m → Place p), IsReps k S.set v →
  ∀ c t x y, Sha.IsLocallyTrivialisedCocycle S.set v {i | v i ∈ pPlaces p} π c t x y → ∃ u m, Sha.Solves S.set v {i | v i ∈ pPlaces p} π 1 c t u m

theorem halves (two : IsUnit (2 : B)) (e : V →+ 𝒜) (inj : Injective e) (sq : ∀ a b, e a * e b = 0) {q : 𝒜ˣ →* Q} (ker : ∀ x, q x = 1 ↔ ∃ m, x.1 = 1 + e m) :
    Halves q := by
  have add (a b) : (1 + e a) * (1 + e b) = 1 + e (a + b) := by simp [mul_add, add_mul, sq, add_assoc]
  constructor <;> simp only [ker, Units.ext_iff, Units.val_mul]
  · rintro x y ⟨a, h⟩ ⟨b, k⟩; rw [h, k, add, add, add_comm a]
  rintro y ⟨a, h⟩
  obtain ⟨a, rfl⟩ := (two.smul_bijective (β := V)).2 a
  refine ⟨⟨1 + e a, 1 + e (-a), by rw [add]; simp, by rw [add]; simp⟩, ⟨⟨a, rfl⟩, by simp only [h, add, two_smul]⟩, ?_⟩
  rintro x ⟨⟨b, k⟩, s⟩
  rw [k, h, add, ← two_smul B b] at s
  exact Units.ext (two.smul_left_cancel.1 (inj (add_left_cancel s)) ▸ k)

variable [MulDistribMulAction (𝔾 p) 𝒜ˣ] [MulDistribMulAction (𝔾 p) Q]

theorem GroupValuedSolution.correct [IsNoetherianRing Λ] (cx : IsHomomorphismSubgroupPair D H k) (lev : D.IsLevel A.set S) (no : NoObs S π) (two : IsUnit (2 : B)) (two' : IsUnit (2 : Λ))
    (triv : ∀ g ∈ D.E.E, ∀ x : 𝒜ˣ, g • x = x) (tr : 𝒜 →ₗ[Λ] 𝒜) (etr : ∀ x : 𝒜ˣ, (complexConjugation p • x).1 = tr x⁻¹.1)
    (e : V →+ 𝒜) (inj : Injective e) (sq : ∀ a b, e a * e b = 0) (ce : ∀ (T : Type) [TopologicalSpace T] (h : T → V), IsCont B h ↔ IsCont Λ fun t => e (h t))
    (q : 𝒜ˣ →* Q) (eq : ∀ (g : 𝔾 p) x, q (g • x) = g • q x) (ker : ∀ x, q x = 1 ↔ ∃ m, x.1 = 1 + e m)
    {c : ∀ v : WildPrime D.K, Dec v.1 →* 𝒜ˣ} (lk : Linked H c) (cc : ∀ v, IsCont Λ fun g => (c v g).1) (r : 𝔾 p → 𝒜ˣ) (j : WildPrime D.K → 𝒜ˣ)
    (h : GroupValuedSolution S H (fun v g => q (c v g)) (fun g => q (r g)) fun v => q (j v)) (cr : IsCont Λ fun g : k.toSubgroup => (r g).1)
    (unr : ∀ a, ∀ i ∈ inertiaOff k.toSubgroup S.set, r (a * i : k.toSubgroup) = r a) (act : ∀ (g : k.toSubgroup) m, r g * e m = e (π g m) * r g)
    (deep : ∀ v ∈ S.primes, ¬ Wild v → ∃ x, q x = q (r (tau v)) ∧ x * r (frob v) = r (frob v) * x) :
    ∃ r' j', GroupValuedSolution S H (fun v => c v) r' j' ∧ (∀ g, q (r' g) = q (r g)) ∧ (∀ v, q (j' v) = q (j v)) ∧ IsCont Λ fun g : H => (r' g).1 := by
  obtain ⟨n, v, hv⟩ : ∃ (n : ℕ) (v : Fin n → D.K.Prime), IsReps k S.set fun i => (v i).place := by
    obtain ⟨n, v, h⟩ := (cx.level lev).exists_reps
    have m (i) := cx.le (D.K.mover_mem (v i))
    refine ⟨n, fun i => D.K.prime (v i), ?_⟩
    simp only [← D.K.mover_smul]
    refine ⟨fun i => (cx.level lev).stable _ (m i) _ (h.mem i), fun w hw => ?_,
      fun i j g hg e => h.inj i j _ (mul_mem (inv_mem (m j)) (mul_mem hg (m i))) (by rw [mul_smul, mul_smul, e, inv_smul_smul])⟩
    obtain ⟨i, g, hg, e⟩ := h.surj w hw
    exact ⟨i, _, mul_mem hg (inv_mem (m i)), by rwa [mul_smul, inv_smul_smul]⟩
  let dec (u : WildPrime D.K) : LocalPair.LG k u.1.place →* Dec u.1 := .mk' (fun g => ⟨⟨g, mem_K u g.2.1 (cx.le_F g.2.2)⟩, g.2.1⟩) fun _ _ => rfl
  have cd (u) : Continuous (dec u) := (continuous_subtype_val.subtype_mk _).subtype_mk _
  obtain ⟨s, cs, us, qs, fr⟩ := Sha.exists_hom (cx.level lev).stable (no n _ hv) e inj sq ce q ker (fun g => r g) cr
    (fun a b => by rw [Subgroup.coe_mul, h.mul _ (cx.eq.le a.2).1 _ (cx.eq.le b.2).1, ← eq, triv _ (cx.eq.le a.2).2, map_mul]) unr act
    (fun i w => (MulAut.conj (j ⟨v i, w⟩)).toMonoidHom.comp ((c ⟨v i, w⟩).comp (dec ⟨v i, w⟩)))
    (fun i w => ((IsCont.const _).mul ((cc _).comp (cd ⟨v i, w⟩))).mul (.const _))
    (fun i w g => show q (j ⟨v i, w⟩ * c ⟨v i, w⟩ (dec ⟨v i, w⟩ g) * (j ⟨v i, w⟩)⁻¹) = _ by
      rw [map_mul, map_mul, map_inv]; exact mul_inv_eq_of_eq_mul (h.frame ⟨v i, w⟩ (dec ⟨v i, w⟩ g)).symm)
    fun i w => by
      obtain ⟨x, a, b⟩ := deep (v i) (S.mem_primes.2 (hv.mem i)) w
      have m := (lev.mem _ (hv.mem i)).resolve_left w
      have l := (A.split _ m).trans D.Γ_le_K
      have t := (isTau_tau (v := v i) w).1
      refine ⟨Subgroup.inclusion cx.le (tau (v i)), Subgroup.inclusion cx.le (frob (v i)), x, _, ?_,
        by rw [← map_mul, Framed.tau_comm (A.isDeep m _), map_mul], b, a, rfl⟩
      refine ⟨?_, A.isDeep m _⟩
      exact { (Deep.marked (v := v i) (A.isDeep m _)).toIsOver with
        isTau := ⟨⟨t.1.1, cx.le t.1.2⟩, fun g h => t.2 g ⟨h.1, l (Place.I_le_D _ h.1)⟩⟩
        isFrob := (Place.Split.isFrob_iff (fun _ h => l h.1) cx.le).1 (isFrob_frob _) }
  obtain ⟨t, et⟩ : ∃ t : 𝔾 p → 𝒜ˣ, ∀ g m, t g = s ⟨g, m⟩ := ⟨fun g => if m : _ then s ⟨g, m⟩ else 1, fun g m => dif_pos m⟩
  have l : LiftOn S q c (fun g => q (r g)) (fun v => q (j v)) t k := by
    refine ⟨fun a x b y => ?_, fun a x => by rw [et a x, qs], fun a x w n i => (et a x).trans (us _ ⟨w, n, i⟩), fun w hw => ?_⟩
    · rw [et a x, et b y, ← map_mul]; exact et _ _
    obtain ⟨i, a, m, rfl⟩ := hv.surj w (S.isLevel.2 hw)
    have w := Place.smul_mem_pPlaces.1 hw
    obtain ⟨x, qx, f⟩ := fr i w
    refine ⟨⟨v i, w⟩, a, m, rfl, x * j ⟨v i, w⟩, by rw [map_mul, qx, one_mul], fun g => ?_⟩
    rw [← mul_assoc, et _ (cx.le g.1.2), show s ⟨_, cx.le g.1.2⟩ * x = x * (j ⟨v i, w⟩ * c ⟨v i, w⟩ g * (j ⟨v i, w⟩)⁻¹) from f ⟨g.1, g.2, cx.le g.1.2⟩]
    group
  have ct : IsCont Λ fun g : k.toSubgroup => (t g).1 := cs.congr fun g => by rw [et g g.2]
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := cx
  · obtain ⟨r', j', a, b, c, d⟩ := l.plain triv h
    exact ⟨r', j', a, b, c, ct.congr fun g => by rw [d g g.2]⟩
  obtain ⟨r', j', a, b, c, d⟩ := l.parallel triv h lev.stable lk eq (halves two e inj sq ker)
  refine ⟨r', j', a, b, c, ?_⟩
  have ck : IsCont Λ fun g : D.k.toSubgroup => (r' g).1 := by
    let z (g : D.k.toSubgroup) : D.k.toSubgroup := ⟨_, D.galois_k.conj_mem _ D.c_mem g g.2⟩
    refine .of_injective (LinearMap.lsmul Λ 𝒜 2) (two'.smul_bijective (β := 𝒜)).1
      ((ct.add ((cs.comp (f := fun g => (z g)⁻¹) (by fun_prop)).map tr)).congr fun g => ?_)
    obtain ⟨m, hm⟩ := (ker (r' g * (t g)⁻¹)).1 (by simp [(d g g.2).1])
    rw [map_inv, ← etr, ← et, ← (d g g.2).2, Units.val_mul, hm, LinearMap.lsmul_apply, two_smul, (Units.mul_inv_eq_iff_eq_mul _).1 hm]
    simp only [add_mul, mul_add, one_mul, ← mul_assoc, sq, zero_mul]; abel
  let z (g : D.F.toSubgroup) : D.k.toSubgroup := ⟨if g.1 ∈ D.E.E then g else g * complexConjugation p, by
    split_ifs with n
    exacts [⟨g.2, n⟩, ⟨D.F.mul_mem g.2 D.c_mem, (Subgroup.mul_mem_iff_of_index_two D.E.index_eq).2 (iff_of_false n fun h => D.c_notMem ⟨D.c_mem, h⟩)⟩]⟩
  refine (ck.comp (f := z) (.subtype_mk (.if (fun g m => ?_) (by fun_prop) (by fun_prop)) _)).congr fun g => ?_
  · exact ((D.E.E.isClopen.preimage continuous_subtype_val).frontier_eq.le m).elim
  · simp only [z]; split_ifs
    exacts [rfl, by rw [a.mul _ g.2 _ D.c_mem, a.junk (complexConjugation p) (by simp), smul_one, mul_one]]

end ArtinAllFields.EF.LocalAtP.Smo
