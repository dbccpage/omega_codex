import Gln.ArtinConjecture.AllFields.EisensteinDivisor.AllTwists.UniversalPair
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.RaisingLemmas
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.MassDefs
import Gln.ArtinConjecture.AllFields.BaseChange.VanishingOrder.AugmentationIdeals
noncomputable section
namespace ArtinAllFields.AllTwists
open ArtinSoluble Iwasawa IsLocalRing EisensteinLadder EisensteinLadder.Desc Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O R C Δ : Type} [CommRing O] [IsCoef p O] [CommRing R] [CommRing C]
  [CommGroup Δ] [TopologicalSpace Δ] {n : ℕ} {S T V : F.Lev} {Th : Theory E O} {𝔰 𝔱 𝔲 : Ideal (S.𝔸 O (n + 1))}

theorem exists_ideal (P : Th.ComplexesTheorems) (hS : S.Large) (h : S.IsSeedPt 𝔰) (k : ℕ) : ∃ K : Ideal (S.𝔸 O (n + 1)), S.eis O _ ^ k ≤ K ∧
    (∀ 𝔱 ≤ 𝔰, S.IsSeedPt 𝔱 → ∀ s ∉ 𝔱, RegMod s K) ∧ ∀ {R : Type} [CommRing R] [IsLocalRing R] (y : Pt O (S.Tor (n + 1)) R),
      y.centre ≤ 𝔰 → S.eis O _ ^ k ≤ RingHom.ker y → (Th.IsPointOfSheet y ↔ K ≤ RingHom.ker y) := by
  obtain ⟨B, _, _, x, ch, rfl, -, dense, lift⟩ := h.exists_chart
  have cpl : AdicCompletionLimits.IsLocalisedAdicCompletion (S.eis O _) x.centre.primeCompl x := ⟨⟨ch.near.complete, (ch.near.over le_rfl).isUnit⟩, ch.noetherian, ch.flat, dense,
    fun o => (lift _ _ ⟨o.1, o.2⟩).exists⟩
  refine ⟨(Th.sheet x ⊔ (S.eis O _).map x ^ k).comap x, Ideal.map_le_iff_le_comap.1 (by rw [Ideal.map_pow]; exact le_sup_right),
    fun 𝔱 le ht s hs b m => primary P hS ch (c := x s) (fun m => hs ?_) k _ (map_mul x s b ▸ m), fun {R} _ _ y le nil => ?_⟩
  · obtain ⟨B', _, _, y, c, rfl, -⟩ := ht.exists_chart
    obtain ⟨g, rfl, -⟩ := lift _ y (c.near.over le)
    replace m := Ideal.mem_map_of_mem g m
    rw [Ideal.map_sup, ← (P.atLevel hS n).sheet_map x g ch.near c.near, ← Sheet.map_pt] at m
    exact sup_le (le_maximalIdeal (P.sheet_ne_top hS c.near)) (Ideal.map_le_iff_le_comap.2 ht.eis_le) m
  have o : AdicCompletionLimits.IsNilpotentOnAndInverts (S.eis O _) x.centre.primeCompl y := ⟨⟨k, nil⟩, fun a m => notMem_maximalIdeal.1 fun h => m (le h)⟩
  obtain ⟨g, rfl, -⟩ := lift _ y ⟨o.isCompleteAndInverts₂.1, o.2⟩
  rw [← Ideal.map_eq_bot_iff_le_ker, Sheet.map_pt, cpl.map_comap le_sup_right, Ideal.map_sup, ← Ideal.map_pow, ← Sheet.map_pt,
    (Ideal.map_eq_bot_iff_le_ker _).2 nil, sup_bot_eq, Ideal.map_eq_bot_iff_le_ker]
  refine ⟨fun on => (P.on_map_iff hS ch.near on.near).1 on, fun z => (P.on_map_iff hS ch.near (.of_nilpotent ?_ nil)).2 z⟩
  have e : S.eis O _ ≤ (x.map g).centre := Ideal.IsPrime.le_of_pow_le (nil.trans (Ideal.ker_le_comap _))
  have : Th.sheet x ⊔ (⨆ i, S.GlobalCharacterIdeal O i).map x ≤ (maximalIdeal R).comap g :=
    sup_le (z.trans (Ideal.ker_le_comap _)) (Ideal.map_le_iff_le_comap.2 ((iSup_le IU_le_eis_ideal).trans e))
  rw [P.sheet_sup_sums hS ch.near, Ideal.map_le_iff_le_comap] at this
  exact (h.iff_of_le le).2 (sup_le e (le_sup_right.trans this))

variable (Th 𝔰) in
structure IsUniv (v : Pt O (S.Tor (n + 1) × Δ) C) : Prop where
  nil : ∃ k : ℕ, S.eis O _ ^ k ≤ RingHom.ker v.fst
  unit : ∀ a ∉ 𝔰, IsUnit (v.fst a)
  tors : tors O _ ≤ RingHom.ker v.snd
  reg : ∀ 𝔱 ≤ 𝔰, S.IsSeedPt 𝔱 → ∀ s ∉ 𝔱, ∀ b, v.fst s * b = 0 → b = 0
  prim : ∀ μ, IsPrimitive (push O (.snd _ Δ) μ) → IsRegularModAll v.fst (v μ)
  on : ∀ {R : Type} [CommRing R] [IsLocalRing R] (g : C →+* R), Th.IsPointOfSheet (v.map g).fst

theorem ker_le {A : Type} [CommRing A] (x : A →+* C) (g : C →+* R) : RingHom.ker x ≤ RingHom.ker (g.comp x) :=
  fun _ h => (congrArg g h).trans g.map_zero

theorem exists_nil [IsLocalRing R] [IsArtinianRing R] {x : Pt O (S.Tor (n + 1)) R} (h : S.IsSeedPt x.centre) :
    ∃ k : ℕ, S.eis O _ ^ k ≤ RingHom.ker x := by
  obtain ⟨k, e⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := R)
  rw [jacobson_eq_maximalIdeal _ bot_ne_top] at e
  exact ⟨k, (Ideal.pow_right_mono h.eis_le k).trans ((Ideal.le_comap_pow x k).trans (Ideal.comap_mono e.le))⟩

theorem exists_univ [IsFiniteZpModule p Δ] (P : Th.ComplexesTheorems) (hS : S.Large) (h : S.IsSeedPt 𝔰) [IsLocalRing R] [IsArtinianRing R]
    {y : Pt O (S.Tor (n + 1) × Δ) R} (on : Th.IsPointOfSheet y.fst) (le : y.fst.centre ≤ 𝔰) (ht : tors O _ ≤ RingHom.ker y.snd) :
    ∃ (C : Type) (_ : CommRing C) (_ : IsNoetherianRing C) (v : Pt O (S.Tor (n + 1) × Δ) C), IsUniv Th 𝔰 v ∧ ∃ g, y = v.map g := by
  obtain ⟨k, nil⟩ := exists_nil on.near.seed
  obtain ⟨K, k1, k2, k3⟩ := exists_ideal P hS h k
  have := h.prime
  obtain ⟨C, _, _, v, a, b, c, d, e, l⟩ := exists_flat Δ 𝔰.primeCompl K
  refine ⟨C, inferInstance, inferInstance, v, ⟨⟨k, k1.trans b⟩, a, c, fun 𝔱 le h s m => d s (k2 𝔱 le h s m), e, fun g => ?_⟩,
    l y (on.near.over le).isUnit ((k3 _ le nil).1 on) ht⟩
  have b := b.trans (ker_le v.fst g)
  exact (k3 (v.fst.map g) (fun s m => by_contra fun n => m ((a s n).map g)) (k1.trans b)).2 b

namespace IsUniv
section
variable {v : Pt O (S.Tor (n + 1) × Δ) C} (h : IsUniv Th 𝔰 v)
include h
theorem over_map (le : 𝔰 ≤ 𝔲) (g : C →+* R) : S.Over 𝔲 (v.map g).fst :=
  ⟨complete_of_nilpotent (h.nil.imp fun k hk => by
    rw [← Ideal.map_pow]; exact (Ideal.map_eq_bot_iff_le_ker _).2 (hk.trans (ker_le v.fst g))), fun a m => (h.unit a (mt (le ·) m)).map g⟩
theorem «over» (le : 𝔰 ≤ 𝔲) : S.Over 𝔲 v.fst := h.over_map le (.id C)
theorem centre [IsLocalRing R] (g : C →+* R) : (v.map g).fst.centre ≤ 𝔰 := fun s m => by_contra fun n => m ((h.unit s n).map g)
theorem eis_le : (S.eis O _).map v.fst ≤ nilradical C :=
  Ideal.map_le_iff_le_comap.2 fun a m => h.nil.imp fun k hk => map_pow v.fst a k ▸ hk (Ideal.pow_mem_pow m k)
end
variable {v : Pt O (S.Tor (n + 1) × T.LevelClassGroup) C} (h : IsUniv Th 𝔰 v)
include h
theorem val (le : 𝔰 ≤ 𝔲) (θ : S.BoundedMeasures 𝔲) (g : C →+* R) : θ.val T (v.map g) = g (θ.val T v) := θ.val_map T v g (h.over le) (h.over_map le g)

theorem prod {ι : Type} [Fintype ι] (μ : ι → Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)) (pr : ∀ i, IsPrimitive (push O (.snd _ _) (μ i))) {c}
    (hc : IsUnit c) : IsRegularModAll v.fst (v c * ∏ i, v (μ i)) := by
  rw [← map_prod, ← map_mul]
  refine h.prim _ ?_
  rw [map_mul, map_prod]
  exact isPrimitive_mul.2 ⟨.of_isUnit (hc.map _), Finset.prod_induction _ _ (fun _ _ a b => isPrimitive_mul.2 ⟨a, b⟩) (.of_isUnit isUnit_one) fun i _ => pr i⟩

theorem uReg_of_reduces (le : 𝔰 ≤ 𝔲) {θ : S.BoundedMeasures 𝔲} (hθ : Reduces θ) (hT : S.DeepLE T) (z : IsPrimitive T.zeta) : IsRegularModAll v.fst (θ.val T v) := by
  obtain ⟨c, e⟩ := hθ T hT
  refine (h.prod (fun i => push O (mulTw hT.le i) (mapCoeff _ (padicIntHom p O) T.zeta)) (fun i => ?_) c.isUnit).of_nil (h.eis_le (e v (h.over le)))
  have : IsLocalHom (padicIntHom p O) := ((local_hom_TFAE _).out 4 1).1 (by
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]; exact PComplete.mem_maximalIdeal p O)
  have e : ((Pt.univ O T.LevelClassGroup).pull (.snd _ _)).pull (mulTw hT.le i) = .univ O _ := (Pt.pull_pull ..).trans (Pt.pull_id _)
  have e (μ) : push O (.snd _ _) (push O (mulTw hT.le i) μ) = μ := RingHom.congr_fun e μ
  rwa [e, isPrimitive_mapCoeff]

theorem euler (P : Th.ComplexesTheorems) (hS : S.Large) (h𝔰 : S.IsSeedPt 𝔰) {w : Place p} (hw : w ∉ S) {φ : F.G} (hφ : w.IsFrob F.G φ) {c : T.LevelClassGroup}
    (hc : ¬ IsOfFinOrder c) : ∃ e, IsRegularModAll v.fst e ∧ ∀ {R : Type} [CommRing R] [IsLocalRing R] (g : C →+* R),
      g e = (Th.hecke (v.map g).fst (F.prime w)).eval ((v.map g).snd.chr c : R) := by
  obtain ⟨B, _, _, x, ch, -, -, -, lift⟩ := h𝔰.exists_chart
  obtain ⟨j, hj, -⟩ := lift _ _ (h.over le_rfl)
  obtain ⟨e, he⟩ : ∃ e, ∀ {R : Type} [CommRing R] [IsLocalRing R] (g : C →+* R),
      g e = (Th.hecke (v.map g).fst (F.prime w)).eval ((v.map g).snd.chr c : R) := by
    refine ⟨(Th.hecke x (F.prime w)).eval₂ j (v.snd.chr c), fun g => ?_⟩
    have e : (v.map g).fst = x.map (g.comp j) := congrArg (Pt.map · g) hj
    rw [e, (P.atLevel hS n).hecke_map x _ ch.near (e ▸ h.on g) w hw, Polynomial.hom_eval₂, Polynomial.eval_map]; rfl
  refine ⟨e, (h.prod (fun i => 1 - of O (S.glob i (S.toCl φ), 1) * of O (1, c)) (fun i => ?_) isUnit_one).of_nil ?_, he⟩
  · simpa using isPrimitive_aeval (A := O) hc (P := 1 - .X) fun e => by simpa using congrArg (Polynomial.eval 0) e
  refine nilpotent_iff_mem_prime.2 fun 𝔭 _ => ?_
  obtain ⟨K, _, g, k⟩ : ∃ (K : Type) (_ : Field K) (g : C →+* K), ∀ a, g a = 0 ↔ a ∈ 𝔭 :=
    ⟨𝔭.ResidueField, inferInstance, algebraMap _ _, fun _ => Ideal.algebraMap_residueField_eq_zero⟩
  rw [← k, map_sub, he, P.hecke_sums hS (h.on g)
    (fun i a m => (k _).2 (nilradical_le_prime 𝔭 (h.eis_le (Ideal.mem_map_of_mem v.fst (IU_le_eis_ideal i m))))) hw hφ]
  simp [Polynomial.eval_prod, Pt.coe_chr, Pt.map_apply]
end IsUniv

variable (θ Ξ : S.BoundedMeasures 𝔲)
variable (Th T 𝔰) in
def DvdOn : Prop := ∀ ⦃R : Type⦄ [CommRing R] [IsLocalRing R] [IsArtinianRing R] (y : Pt O (S.Tor (n + 1) × T.LevelClassGroup) R),
  Th.IsPointOfSheet y.fst → y.fst.centre ≤ 𝔰 → tors O _ ≤ RingHom.ker y.snd → θ.val T y ∣ Ξ.val T y

variable (Th) in
def HasEuler : Prop := ∀ T, S.DeepLE T → ∀ w ∉ T, w.IsDeep F.G → ∀ φ : F.G, w.IsFrob F.G φ →
  ∀ ⦃R : Type⦄ [CommRing R] [IsLocalRing R] [IsArtinianRing R] (y : Pt O (S.Tor (n + 1) × T.LevelClassGroup) R), Th.IsPointOfSheet y.fst → y.fst.centre ≤ 𝔲 →
    Associated (θ.val (T.add w) (y.pull (.prodMap (.id _) (lower (T.le_add w)))))
      ((Th.hecke y.fst (F.prime w)).eval (y.snd.chr (T.toCl φ) : R) * θ.val T y)

variable {θ Ξ} (P : Th.ComplexesTheorems) (hS : S.Large) (h𝔰 : S.IsSeedPt 𝔰) (l : 𝔰 ≤ 𝔲) (hT : S.DeepLE T)
include P hS h𝔰 l hT

theorem DvdOn.spread (h : DvdOn T Th 𝔱 θ Ξ) (hθ : Reduces θ) (z : IsPrimitive T.zeta) (h𝔱 : S.IsSeedPt 𝔱) (le : 𝔱 ≤ 𝔰) : DvdOn T Th 𝔰 θ Ξ := by
  intro R _ _ _ y on hc ht
  obtain ⟨C, _, _, v, u, g, rfl⟩ := exists_univ P hS h𝔰 on hc ht
  have := h𝔱.prime
  obtain ⟨s, m, d⟩ := exists_dvd_mul_of_artinian (c := θ.val T v) (b := Ξ.val T v) (𝔱.primeCompl.map v.fst) fun R _ _ _ g k => by
    rw [← u.val l, ← u.val l]
    exact h _ (u.on g) (fun s m => by_contra fun n => m (k _ ⟨s, n, rfl⟩)) (u.tors.trans (ker_le v.snd g))
  obtain ⟨s, m, rfl⟩ := m
  rw [u.val l, u.val l]
  exact map_dvd g ((u.uReg_of_reduces l hθ hT z).swap (u.reg 𝔱 le h𝔱 s m) d)

theorem DvdOn.cancel {w : Place p} (h : DvdOn (T.add w) Th 𝔰 θ Ξ) (hθ : HasEuler Th θ) (hΞ : HasEuler Th Ξ) (hw : w ∉ T) (hd : w.IsDeep F.G)
    {φ : F.G} (hφ : w.IsFrob F.G φ) (hi : ¬ IsOfFinOrder (T.toCl φ)) : DvdOn T Th 𝔰 θ Ξ := by
  intro R _ _ _ y on hc ht
  obtain ⟨C, _, _, v, u, g, rfl⟩ := exists_univ P hS h𝔰 on hc ht
  obtain ⟨e, r, he⟩ := u.euler P hS h𝔰 (mt (hT.le ·) hw) hφ hi
  rw [u.val l, u.val l]
  refine map_dvd g (r.cancel (dvd_of_forall_artinianLocal_dvd fun R _ _ _ g => ?_))
  rw [map_mul, map_mul, he, ← u.val l, ← u.val l]
  have on := u.on g
  have hc := u.centre g
  have ht : tors O _ ≤ RingHom.ker (v.map g).snd := u.tors.trans (ker_le v.snd g)
  generalize v.map g = y at on hc ht
  have e : (y.pull (.prodMap (.id _) (lower (T.le_add w)))).fst = y.fst :=
    (Pt.pull_pull ..).trans (congrArg y.pull (ContinuousMonoidHom.ext fun _ => Prod.ext rfl (map_one (lower (T.le_add w)))))
  refine (hθ T hT w hw hd φ hφ y on (hc.trans l)).symm.dvd.trans
    ((h _ (by rwa [e]) (by rwa [e]) ?_).trans (hΞ T hT w hw hd φ hφ y on (hc.trans l)).dvd)
  simp only [tors, Pt.augIdeal_le_ker, Pt.chr_pull] at ht ⊢
  exact fun a m => ht _ ((lower (T.le_add w)).toMonoidHom.isOfFinOrder m)

end ArtinAllFields.AllTwists
