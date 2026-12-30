import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.AdicCompletion.ExtendedDerivations

noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.M
variable {q : ℕ} [Fact q.Prime] {E : Type} [NormedCommRing E] [IsUltrametricDist E] [NormedAlgebra ℚ_[q] E] [CompleteSpace E]
variable {n g : ℕ} {κ A Λ : Type} [CommRing A] [CommRing Λ]

theorem der_sum {R ι : Type} [CommRing R] (s : Finset ι) (δ : ι → Derivation ℤ R R) (x : R) : (∑ i ∈ s, δ i) x = ∑ i ∈ s, δ i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, Derivation.add_apply, ih]

def zs {B M : Type} [CommRing B] [CommRing M] (f : B →+* M) (δ : B →+ M) (d : Fin g → B →+ B) (a : Fin g → M)
    (hδ : ∀ x y, δ (x * y) = f x * δ y + f y * δ x) (lb : ∀ k x y, d k (x * y) = x * d k y + y * d k x)
    (h1 : δ 1 = ∑ k, a k * f (d k 1)) : Subring B where
  carrier := {x | δ x = ∑ k, a k * f (d k x)}
  zero_mem' := by simp
  one_mem' := h1
  neg_mem' := fun {x} (hx : _ = _) => show _ = _ by simp [hx]
  add_mem' := fun {x y} (hx : _ = _) (hy : _ = _) => show _ = _ by simp only [map_add, hx, hy, mul_add, Finset.sum_add_distrib]
  mul_mem' := fun {x y} (hx : _ = _) (hy : _ = _) => show _ = _ by
    rw [hδ, hx, hy, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [lb, map_add, map_mul, map_mul]; ring
theorem natCast_mul_mem_of_natCast_eq_zero {B M : Type} [CommRing B] [CommRing M] {f : B →+* M} {δ : B →+ M} {d : Fin g → B →+ B} {a : Fin g → M} {hδ lb h1}
    (k : ℕ) (hq : (k : M) = 0) (z : B) : k * z ∈ zs f δ d a hδ lb h1 := show _ = _ by
  simp only [map_q, map_mul, map_natCast, hq, zero_mul, mul_zero, Finset.sum_const_zero]

def hatD (X : Dat A n g κ) (π : A →+* E) (L : Subring E) (d : Fin (g + g) → Derivation ℤ E E) (D : Fin n → Derivation ℤ E E) : Dat E n g κ where
  L := L
  B s := (chB L (fun a b => π (X.u a b)) s).topologicalClosure
  G s := (chG (chB L (fun a b => π (X.u a b)) s).topologicalClosure (fun i k => π (X.ph i k)) s).topologicalClosure
  u a b := π (X.u a b)
  ph i k := π (X.ph i k)
  d := d
  D := D
  c ν := (X.c ν).map π
  y ν := π (X.y ν)

variable {X : Dat A n g κ} {H : A} {ρ : X.L →+* Λ} {D₀ : Fin n → Derivation ℤ Λ Λ} {π : A →+* E} {j : Λ →+* E} {v : E}
  {R : Subring E} {d : Fin (g + g) → Derivation ℤ E E} {D : Fin n → Derivation ℤ E E}

omit [IsUltrametricDist E] [NormedAlgebra ℚ_[q] E] [CompleteSpace E] in
theorem mapB (hG : X.Gen) {L : Subring E} (hL : ∀ x ∈ X.L, π x ∈ L) {s x} (hx : x ∈ X.B s) : π x ∈ chB L (fun a b => π (X.u a b)) s := by
  rw [← chB_map π X.L L hL, ← (hG.1 s).1]
  exact (le_sup_left : (X.B s).map π ≤ _) ⟨x, hx, rfl⟩

variable (h : Mid q X H ρ D₀ π j v R d D) (hG : X.Gen) (hR : X.Rules)
section
omit [IsUltrametricDist E] [NormedAlgebra ℚ_[q] E] [CompleteSpace E]
include h
theorem Mid.mL (x) (hx : x ∈ X.L) : π x ∈ j.range := ⟨_, (h.agr ⟨x, hx⟩).symm⟩
include hG
theorem Mid.mB {s x} (hx : x ∈ X.B s) : π x ∈ (hatD X π j.range d D).B s := Subring.le_topologicalClosure _ (mapB hG h.mL hx)
theorem Mid.mG {s x} (hx : x ∈ X.G s) : π x ∈ (hatD X π j.range d D).G s := by
  rw [(hG.1 s).2] at hx
  exact Subring.le_topologicalClosure _ (chG_le (S := Subring.comap π (chG ((hatD X π j.range d D).B s) (fun i k => π (X.ph i k)) s)) (fun y hy => B_le _ _ _ (h.mB hG hy))
    (fun i hi k => phi_mem_extendedChart _ (fun i k => π (X.ph i k)) hi k) hx)
include hR
theorem Mid.rules (hc : ∀ ν μ x, D₀ ν (D₀ μ x) = D₀ μ (D₀ ν x)) : (hatD X π j.range d D).Rules := by
  have c1 := fun s => cont (d s) (h.hd s).2.2
  have c2 := fun s => cont (D s) (h.hD s).2.2
  have a1 := fun s => (h.hd s).1
  have a2 := fun s => (h.hd s).2.1
  have a3 := fun s => (h.hD s).1
  have a4 := fun s => (h.hD s).2.1
  refine ⟨⟨hR.coc.1, fun i => (congrArg π (hR.coc.2.1 i)).trans (map_one π), fun a b c => (map_mul π _ _).symm.trans (congrArg π (hR.coc.2.2 a b c))⟩,
    ⟨fun s t x => ?_, fun s t x => ?_, fun ν s x => ?_⟩, ⟨?_, fun ν => ⟨?_, fun s t => h.mL _ ((hR.base.2 ν).2.1 s t), h.mL _ (hR.base.2 ν).2.2.1, fun μ => ?_⟩⟩,
    fun a b k => ⟨?_, ?_, ?_⟩, fun i k l => ⟨?_, ?_, ?_⟩, fun ν i => ⟨fun k => ?_, fun b => ?_⟩⟩
  · exact sub_eq_zero.1 (h.zero ⁅d s, d t⁆ (((c1 s).comp (c1 t)).sub ((c1 t).comp (c1 s)))
      (fun x => by simp only [Derivation.commutator_apply, a1, hR.com.1 s t, sub_self])
      (fun x => by simp only [Derivation.commutator_apply, a2, map_zero, sub_self]) x)
  · exact sub_eq_zero.1 (h.zero ⁅D s, D t⁆ (((c2 s).comp (c2 t)).sub ((c2 t).comp (c2 s)))
      (fun x => by simp only [Derivation.commutator_apply, a3, hR.com.2.1 s t, sub_self])
      (fun x => by simp only [Derivation.commutator_apply, a4, hc s t, sub_self]) x)
  · have e : ∀ y, (⁅D ν, d s⁆ + ∑ t, π (X.c ν t s) • d t) y = D ν (d s y) - d s (D ν y) + ∑ t, π (X.c ν t s) * d t y := fun y => by
      rw [Derivation.add_apply, der_sum]; rfl
    have := h.zero _ (by
      rw [funext e]
      exact (((c2 ν).comp (c1 s)).sub ((c1 s).comp (c2 ν))).add (continuous_finset_sum _ fun t _ => continuous_const.mul (c1 t)))
      (fun x => by simp only [e, a1, a3, hR.com.2.2 ν s, map_sub, map_sum, map_mul]; ring) (fun x => by rw [e]; simp [a2, a4]) x
    rw [e] at this
    change D ν (d s x) = d s (D ν x) - ∑ t, π (X.c ν t s) * d t x
    linear_combination this
  · rintro s _ ⟨x, rfl⟩
    exact a2 s x
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, (a4 ν x).symm⟩
  · refine (a3 _ _).trans ?_
    rw [(hR.base.2 ν).2.2.2]; split_ifs <;> simp
  · exact (a1 _ _).trans (by rw [(hR.du a b k).1, map_zero])
  · exact (a1 _ _).trans (by rw [(hR.du a b k).2.1, map_mul, map_sub]; rfl)
  · exact (a1 _ _).symm ▸ h.mB hG (hR.du a b k).2.2
  · refine (a1 _ _).trans ?_
    rw [(hR.dph i k l).1]; split_ifs <;> simp
  · exact (a1 _ _).trans ((congrArg π (hR.dph i k l).2.1).trans (a1 _ _).symm)
  · exact (a1 _ _).symm ▸ h.mB hG (hR.dph i k l).2.2
  · exact (a3 _ _).symm ▸ h.mG hG ((hR.hor ν i).1 k)
  · have := h.mB hG ((hR.hor ν i).2 b)
    simp only [map_add, map_sum, map_mul, ← a1, ← a3] at this
    exact this
end

include h hG hR
omit [CompleteSpace E] in
theorem Mid.om [Fintype κ] (hO : X.Om 0) : (hatD X π j.range d D).Om q := by
  intro i
  obtain ⟨b, hb, hO⟩ := hO i
  have a1 := fun s => (h.hd s).1
  let B := (hatD X π j.range d D).B {i}
  have sB : Sat q B := (h.prB _ (Set.singleton_nonempty i)).sat
  have lB : chB j.range (fun a b => π (X.u a b)) {i} ≤ B := Subring.le_topologicalClosure _
  let r : X.B {i} →+* B := (π.comp (X.B {i}).subtype).codRestrict B fun x => h.mB hG x.2
  refine ⟨fun l a => r (b l a), fun k l => ?_, fun M _ f δ hq hδ h0 => ?_⟩
  · have := congrArg π (hb k l)
    simp only [map_sum, map_mul, ← a1, apply_ite π, map_one, map_zero] at this
    exact this
  obtain ⟨a, ha⟩ := hO M (f.comp r) (δ.comp r.toAddMonoidHom) Nat.cast_zero
    (fun x y => (congrArg δ (map_mul r x y)).trans (hδ _ _)) fun x hx => h0 _ (h.mL _ hx)
  have st : ∀ k, B ≤ dst (d (zi k)) B B le_rfl := fun k => Subring.topologicalClosure_minimal _ (chartSubring_le (by
      rintro _ ⟨x, rfl⟩
      exact ⟨lB (L_le _ _ _ ⟨x, rfl⟩), by rw [(h.hd _).2.1]; exact zero_mem _⟩) (by
      rintro _ rfl c
      exact ⟨h.mB hG (transition_mem_chartRing hG (Set.mem_singleton _) c), by rw [a1]; exact h.mB hG (hR.du _ c k).2.2⟩))
    (sB.1.inter (sB.1.preimage (cont _ (h.hd _).2.2)))
  let dB : Fin g → B →+ B := fun k => AddMonoidHom.mk' (fun x => ⟨d (zi k) x, (st k x.2).2⟩) fun x y => Subtype.ext (map_add _ _ _)
  have lb : ∀ k x y, dB k (x * y) = x * dB k y + y * dB k x := fun k x y => Subtype.ext ((d (zi k)).leibniz x y)
  have z0 : ∀ x : B, x.1 ∈ j.range → δ x = ∑ k, a k * f (dB k x) := fun x hx => by
    have : ∀ k, dB k x = 0 := fun k => Subtype.ext (by
      obtain ⟨y, hy⟩ := hx
      exact (congrArg _ hy.symm).trans ((h.hd _).2.1 y))
    simp [h0 x hx, this]
  let Z : Subring B := zs f δ dB a hδ lb (z0 1 (one_mem _))
  have hZ : chB j.range (fun a b => π (X.u a b)) {i} ≤ Z.map B.subtype := chartSubring_le (fun x hx => ⟨⟨x, lB (L_le _ _ _ hx)⟩, z0 _ hx, rfl⟩) (by
    rintro _ rfl c
    refine ⟨r ⟨_, transition_mem_chartRing hG (Set.mem_singleton _) c⟩, (ha _ (fun k => ⟨_, (hR.du _ c k).2.2⟩) fun k => rfl).trans (Finset.sum_congr rfl fun k _ => ?_), rfl⟩
    exact congrArg (fun z => a k * f z) (Subtype.ext (a1 _ _).symm))
  refine ⟨a, fun x x' hx => ?_⟩
  obtain ⟨_, hy, h1⟩ := near_of_cl x.2 one_pos
  obtain ⟨y, hy', rfl⟩ := hZ hy
  obtain ⟨z, hz⟩ := sB.divp h.dis 1 (x - y) (by rw [pow_one]; exact h.dis _ h1)
  have h2 : x - y ∈ Z := by
    rw [hz, pow_one]; exact natCast_mul_mem_of_natCast_eq_zero q hq z
  have h3 : x ∈ Z := sub_add_cancel x y ▸ add_mem h2 hy'
  exact Eq.trans h3 (Finset.sum_congr rfl fun k _ => congrArg (fun z => a k * f z) (Subtype.ext (hx k).symm))

omit [CompleteSpace E] in
theorem Mid.satG (hH : H ∈ X.B Set.univ) (s : Set κ) (hs : s.Nonempty) : Sat q ((hatD X π j.range d D).G s) ∧
    ∀ x ∈ (hatD X π j.range d D).G s, (∀ k, d (wi k) x = 0) → x ∈ (hatD X π j.range d D).B s := by
  have pB := h.prB s hs
  obtain ⟨i, hi⟩ := hs
  let S : Subring E := R ⊓ derivationKernel₂ fun k => d (wi k)
  have m1 : ∀ x ∈ X.B Set.univ, π x ∈ S := fun x hx => ⟨h.mem.1 x, fun k => by rw [(h.hd _).1, gw hG hR _ hx k, map_zero]⟩
  have m2 : ∀ x, j x ∈ S := fun x => ⟨h.mem.2.1 x, fun k => (h.hd _).2.1 x⟩
  have pw : Pw q (fun k => d (wi k)) (fun k => π (X.ph i k)) S R :=
    ⟨h.dis, fun k => (h.hd _).2.2, fun k x hx => hx.2 k, fun k l => by rw [(h.hd _).1, (hR.dph i k l).1]; split_ifs <;> simp, h.pr,
      h.gen _ (fun x => (Subring.closure_le (t := Subring.comap π (Subring.closure ((S : Set E) ∪ Set.range fun k => π (X.ph i k))))).2 (by
        rintro y (hy | ⟨k, rfl⟩)
        exacts [Subring.subset_closure (.inl (m1 y hy)), Subring.subset_closure (.inr ⟨k, rfl⟩)]) (gtop hG hR i x))
        (fun x => Subring.subset_closure (.inl (m2 x))) (Subring.subset_closure (.inl ⟨h.mem.2.2, inv_mem_derivationKernel _ h.inv (m1 H hH).2⟩)),
      inf_le_left, fun k => h.mem.1 _⟩
  have hB : chB j.range (fun a b => π (X.u a b)) s ≤ S :=
    chartSubring_le (by rintro _ ⟨x, rfl⟩; exact m2 x) fun a _ b => m1 _ (transition_mem_chartRing hG (Set.mem_univ a) b)
  have e : (hatD X π j.range d D).G s =
      (Subring.closure ((chB j.range (fun a b => π (X.u a b)) s : Set E) ∪ Set.range fun k => π (X.ph i k))).topologicalClosure := by
    refine le_antisymm (Subring.topologicalClosure_minimal _ (chG_le (closure_mono fun x hx => Subring.subset_closure (.inl hx)) fun a ha k =>
      Subring.le_topologicalClosure _ (chartExtension_le_closure_single (ph := fun i k => π (X.ph i k)) (s := s) i (fun b hb l => ?_) (phi_mem_extendedChart _ _ ha k)))
      (Subring.isClosed_topologicalClosure _)) (closure_mono (Subring.closure_le.2 ?_))
    · rw [← map_sub]; exact mapB hG h.mL (primitive_sub_mem_chartRing hG hR hi hb l)
    · rintro y (hy | ⟨k, rfl⟩)
      exacts [B_le _ _ _ (Subring.le_topologicalClosure _ hy), phi_mem_extendedChart _ (fun i k => π (X.ph i k)) hi k]
  rw [e]
  exact ⟨(pw.prG hB pB).sat, fun x hx h0 => pw.const hB hx h0⟩

theorem Mid.ok [Fintype κ] (hq : q ≠ 2) (hO : X.Om 0) (hH : H ∈ X.B Set.univ) (hc : ∀ ν μ x, D₀ ν (D₀ μ x) = D₀ μ (D₀ ν x)) :
    Amb.Ok (q := q) ⟨E, hatD X π j.range d D⟩ := by
  have hp : ∀ i k, ‖π (X.ph i k)‖ ≤ 1 := fun i k => h.pr.1 _ (h.mem.1 _)
  refine ⟨⟨hq, h.one, h.dis⟩, ⟨h.rules hG hR hc, h.om hG hR hO, h.nc.coh h.dis h.one.le hR.coc.1.some hp h.satL (fun s hs => (h.prB s hs).sat)
    (fun s => (L_le _ _ _).trans (Subring.le_topologicalClosure _)) (fun s s' hs => closure_mono (chB_mono _ _ hs)) fun a b k => ?_⟩,
    fun s => ⟨rfl, rfl⟩, ⟨h.satL, fun s hs => ⟨(h.prB s hs).sat, h.satG hG hR hH s hs⟩⟩, h.nc.tf hp,
    fun x => ⟨fun s => (h.hd s).2.2 x, fun s => (h.hD s).2.2 x⟩, fun x hx => closure_mono (h.gen _ (fun y => ?_) (fun y => ?_) ?_) (h.den x hx)⟩
  · rw [← map_sub]; exact h.mB hG (primitive_sub_mem_chartRing hG hR (by simp) (by simp) k)
  · exact Subring.subset_closure (.inl (h.mG hG (by rw [hG.2]; trivial)))
  · exact Subring.subset_closure (.inl (Subring.le_topologicalClosure _ (B_le _ _ _ (Subring.le_topologicalClosure _ (L_le _ _ _ ⟨y, rfl⟩)))))
  · exact Subring.subset_closure (.inr ⟨h.pr.1 _ h.mem.2.2, _, h.mB hG hH, h.inv⟩)

end MumfordTateTateForms.LG.LevelRing.M

namespace MumfordTateTateForms.LG.LevelRing
open M
theorem hatRow_of : HatRow := by
  intro q _ n g κ A Λ _ _ _ X H ρ hq hG hR hS hT hH hH' hρ _ _ D₀ hD hc
  obtain ⟨R, _, π, j, v, hP⟩ := exists_pre q X H ρ hR.coc.1.some (baseRing_le_chartRing_of_gen hG) hT hH' hρ
  letI : Algebra ℤ_[q] R := (j.comp (nonempty_padicInt_ringHom₂ Λ).some).toAlgebra
  obtain ⟨E, _, _, _, _, ι, hC⟩ := exists_cmp (q := q) hP.tf
  obtain ⟨d, D, h⟩ := exists_mid hP hC hG hR hT D₀ hD
  exact ⟨⟨E, hatD X (ι.comp π) (ι.comp j).range d D⟩, ι.comp π,
    RingEquiv.ofBijective (ι.comp j).rangeRestrict ⟨fun x y e => h.inj (congrArg Subtype.val e), RingHom.rangeRestrict_surjective _⟩,
    ⟨h.ok hG hR hq hS.1 hH hc, ⟨h.agr, fun _ _ => rfl, fun _ _ => rfl, fun s x => ((h.hd s).1 x).symm, ⟨_, hC.le v, h.inv⟩,
      fun ν => ⟨fun x => ((h.hD ν).1 x).symm, rfl, rfl⟩⟩, h.univ, h.chart⟩, fun ν => (h.hD ν).2.1⟩
end MumfordTateTateForms.LG.LevelRing
