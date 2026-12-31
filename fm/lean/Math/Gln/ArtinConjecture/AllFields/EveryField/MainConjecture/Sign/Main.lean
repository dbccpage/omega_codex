import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Sign.Term
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.WeightCharacter.FlatCompletion
noncomputable section
namespace ArtinAllFields.EF.MC.CharacterRelations
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Iwasawa IsLocalRing Filter Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {B : Base p} {K : Fld E} [B.Over K.G] {S S₀ S₁ T : K.Lev} {R O ι I J : Type} [CommRing R] [IsCNL R] [PComplete p R]
  [CommRing O] [IsCNL O] [PComplete p O] [Ints p O] [Fintype ι] [DecidableEq ι] (𝔤 : Ground B K)

theorem exists_factor {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (φ : LocallyConstant G ℤ) :
    ∃ V : OpenSubgroup G, ∀ g : G, φ (g : G ⧸ V.toSubgroup).out = φ g := by
  choose U hU using fun n => BoundaryRing₂.exists_sat (φ.2.isClopen_fiber n)
  obtain ⟨V, hV⟩ := (φ.range_finite.image U).bddBelow
  exact ⟨V, fun g => (hU (φ g)).mono (hV ⟨_, ⟨g, rfl⟩, rfl⟩) g _ (QuotientGroup.out_eq' _).symm rfl⟩

omit [B.Over K.G] in
theorem triv_of_ker {X : K.Lev} {Q} {U : OpenSubgroup S.LevelClassGroup} (h : IsKer X.set Q U) : Triv X U :=
  fun w hw g hg => (QuotientGroup.eq_one_iff (N := U.toSubgroup) _).1 (h.tame.triv w hw g hg)

theorem ind_one_mul_virt_eq_virt (U : OpenSubgroup S.LevelClassGroup) : ind K (fun g => 1 * virtualCharacter U g) = virtualCharacter U := funext fun g => by
  have : Subsingleton (K.G ⧸ K.G.subgroupOf K.G) := by rw [Subgroup.subgroupOf_self]; exact QuotientGroup.subsingleton_quotient_top
  have e (q : K.G) : virtualCharacter U (q⁻¹ * g * q) = virtualCharacter U g := by unfold virtualCharacter; rw [map_mul, map_mul, map_inv, inv_mul_cancel_comm]
  rw [ind, finsum_eq_single _ default fun _ h => (h (Subsingleton.elim _ _)).elim, dif_pos (Subtype.prop _), one_mul]
  exact e _

theorem exists_setup (hK : IsFixedField K.G) {X} (m : Mod X S₁) (l : S₁ ≤ T) : ∃ D : Setup X S₁, D.T = T := by
  obtain ⟨T', st⟩ := exists_stages hK T
  have ev := Stages.mod hK (stages_const hK m.2) st l
  have ex (n : ℕ) : ∃ k, Mod S₁ (T' k) ∧ (Mod S₁ (T' n) → k = n) := (em _).elim (fun h => ⟨n, h, fun _ => rfl⟩) fun h => ev.exists.imp fun _ k => ⟨k, h.elim⟩
  choose k hk e using ex
  exact ⟨⟨m, T, fun n => T' (k n), ⟨st.1.imp fun _ h _ => h _, fun v => (st.2 v).trans (eventually_congr (ev.mono fun n h => by rw [e n h]))⟩, l, hk,
    (nonempty_gauss p _).some⟩, rfl⟩

theorem star_retract [Algebra O R] [IsLocalHom (algebraMap O R)] (r : R →ₗ[O] O) (one : r 1 = 1) {𝔞 : Ideal O} {U : OpenSubgroup S.LevelClassGroup} {θ Ξ}
    (h : Star (𝔞.map (algebraMap O R)) U (measureRingMap (algebraMap O R) θ) (measureRingMap (algebraMap O R) Ξ)) : Star 𝔞 U θ Ξ := by
  obtain rfl | ne := eq_or_ne 𝔞 ⊤
  · exact ⟨0, by rw [Ideal.map_top]; trivial⟩
  have le : (𝔞.map (algebraMap O R)).restrictScalars O ≤ Submodule.comap r 𝔞 := by simpa using Submodule.smul_top_le_comap_smul_top 𝔞 r
  generalize 𝔞.map (algebraMap O R) = 𝔟 at h le
  have : Nontrivial (R ⧸ 𝔟) := Ideal.Quotient.nontrivial_iff.2 fun e => ne (𝔞.eq_top_iff_one.2 (one ▸ le (𝔟.eq_top_iff_one.1 e)))
  have : IsCNL (R ⧸ 𝔟) := isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk 𝔟) Ideal.Quotient.mk_surjective
  have : PComplete p (R ⧸ 𝔟) := .of_mem (maximalIdeal _) (map_nonunit (Ideal.Quotient.mk 𝔟) _ (PComplete.mem_maximalIdeal p R))
  have : IsLocalHom (algebraMap O (R ⧸ 𝔟)) := RingHom.isLocalHom_comp (Ideal.Quotient.mk 𝔟) (algebraMap O R)
  have e (θ : 𝔸 O S.LevelClassGroup) : measureRingMap (Ideal.Quotient.mk 𝔟) (measureRingMap (algebraMap O R) θ) = measureRingMap (algebraMap O (R ⧸ 𝔟)) θ :=
    (mapCoeff_mapCoeff ..).trans (congrArg (mapCoeff _ · θ) (RingHom.ext (𝕆.map_map (algebraMap O R) (Ideal.Quotient.mk 𝔟))))
  replace h := h.map (Ideal.Quotient.mk 𝔟)
  rw [e, e, Ideal.map_quotient_self] at h
  exact Star.descend (Submodule.mapQ _ _ r le ∘ₗ (Submodule.Quotient.restrictScalarsEquiv O 𝔟).symm.toLinearMap) (congrArg (Ideal.Quotient.mk 𝔞) one) h

section
variable (x : MatRep K.G ι O) (θ : Sys K O) (𝔟 : Ideal (UltraRing O)) (U : OpenSubgroup S.LevelClassGroup)

def xiU : Sys K (UltraRing O) := Xi B 𝔤.t ((algebraMap O _).comp Ints.unr) (x.map (algebraMap O _))

def Good (T : K.Lev) : Prop := ∃ (l : S ≤ T) (T' : _) (Θ : _), Stages T T' ∧ IsLim (fun m => θ (T' m)) Θ ∧ Star 𝔟 (raise l U) Θ (xiU 𝔤 x T)

variable {𝔤 x θ 𝔟 U} (hx : Small S₀ x) (m : Mod S₀ S) (hθ : 𝔤.IsEigen S₀ x θ)
include hx m hθ

theorem Good.step (h : Good 𝔤 x θ 𝔟 U T) (l₀ : S ≤ S₁) (l : S₁ ≤ T) (k : ∀ v ∈ T.primes \ S₁.primes, Deep v → ¬ IsOfFinOrder (S₁.toCl (frob v)))
    {S' a} (ss : Stages S₁ S') (ha : IsLim (fun m => θ (S' m)) a) {V : OpenSubgroup S₁.LevelClassGroup} (hV : ∀ g, S₁.toCl g ∈ V ↔ S.toCl g ∈ U) :
    Star 𝔟 V a (xiU 𝔤 x S₁) := by
  obtain ⟨l', T', Θ, st, lim, h⟩ := h
  rw [show raise l' U = raise l V from OpenSubgroup.ext ((toCl_surjective _ _).forall.2 fun g =>
    (mem_raise l' U g).trans ((mem_raise l V g).trans (hV g)).symm)] at h
  have sm := hx.mono (m.1.trans l₀)
  have ev := Stages.mod 𝔤.field (stages_const 𝔤.field m.2) ss l₀
  obtain ⟨u, hu, e⟩ := Xi_down B 𝔤.t ((algebraMap O (UltraRing O)).comp Ints.unr) (sm.map (algebraMap O _)) l
  have dn := IsLim.down_eq 𝔤.field ss sm (ev.mono fun _ h => hx.mono (m.1.trans h.1)) (repLim_const 𝔤.field m.2 (hx.mono m.1).1) ha st l lim
    ((ev.and (Stages.mod 𝔤.field ss st l)).mono fun _ h l => hθ.norms _ _ l ⟨m.1.trans h.1.1, h.1.2⟩ ⟨m.1.trans (h.1.1.trans l), h.2.2⟩)
  exact (Star.cancel (φ := low l) h (Cl.map_surjective _ l) (primitive_euler (sm.map (algebraMap O (UltraRing O))) k) dn e).congr le_rfl
    ((sim_equivalence (p := p) _).refl _) ((sim_equivalence (p := p) _).symm
      ⟨u, algebraMap (𝕆 (UltraRing O)) _ 1, hu, isUnit_one.map _, BoundaryRing₂.supp_alg _ V.one_mem, by rw [map_one, mul_one]; rfl⟩)

theorem Good.vis {X Q} (v : IsVisibleExtension X Q S₁ T) (l : S ≤ S₁) : S₁ ≤ T ∧ (Good 𝔤 x θ 𝔟 U T → Good 𝔤 x θ 𝔟 U S₁) := by
  induction v with
  | refl => exact ⟨le_rfl, id⟩
  | @tail T _ _ s ih =>
    replace l := l.trans ih.1
    obtain ⟨T', st⟩ := exists_stages 𝔤.field T
    obtain ⟨N, hN⟩ := hθ.pole
    obtain ⟨a, ha⟩ := DeterminantLimit.exists_lim 𝔤.field st ((Stages.mod 𝔤.field (stages_const 𝔤.field m.2) st l).mono fun n h => hN (T' n) ⟨m.1.trans h.1, h.2⟩)
    exact ⟨ih.1.trans s.1.1, fun h => ih.2 ⟨l, T', a, st, ha, h.step hx m hθ l s.1.1 (fun v h _ => (s.2 v h).1) st ha (mem_raise l U)⟩⟩

theorem Good.fixed {𝔞 : Ideal O} (h : Good 𝔤 x θ (𝔞.map (algebraMap O _)) U T) (fx : ∀ w ∈ T, w.IsFixed) (l : 𝔤.X ≤ S) (tr : Triv 𝔤.X U) :
    Star 𝔞 U (θ S) (Xi B 𝔤.t Ints.unr x S) := by
  have st := stages_const 𝔤.field m.2
  obtain ⟨r, one⟩ := An.flat_retraction (Λ := O) (w := (1 : UltraRing O)) (by simp [← UltraRing.maximalIdeal_eq])
  exact star_retract r one ((h.step hx m hθ le_rfl h.1 (fun v hv d => (d.1 (fx _ (T.mem_primes.1 (Finset.mem_sdiff.1 hv).1))).elim) st
    (isLim_const 𝔤.field m.2 st (θ S)) fun _ => .rfl).congr le_rfl ((sim_equivalence (p := p) _).refl _) (tr.xi B l (hx.mono m.1) 𝔤.t Ints.unr _))
end

variable {j : Blk.Unr p →+* R} {x : MatRep K.G ι R} {mem : I → R →+* O} [∀ a, IsLocalHom (mem a)] (hm : Members j mem)
include hm

theorem of_induced [Fact (p ≠ 2)] {𝔞 f} (h : f ∈ induced K 𝔤.X.set (𝔤.IsFinal j mem x 𝔞)) : ∀ᶠ N in atTop, Small (lev K N) x → ∀ D : Setup 𝔤.X (lev K N),
    IsPrimitive (Xi B 𝔤.t j x D.T) → ∀ k, ∃ v ∈ 𝔞.map (algebraMap R _), ∀ a, (f, UltraRing.map (mem a) v) ∈ pairs 𝔤 D k (x.map (mem a)) := by
  induction h using AddSubgroup.closure_induction with
  | zero => exact .of_forall fun _ _ _ _ _ => ⟨0, zero_mem _, fun _ => by rw [map_zero]; exact zero_mem _⟩
  | neg _ _ h => exact h.mono fun _ h s D pr k => let ⟨v, m, h⟩ := h s D pr k; ⟨-v, neg_mem m, fun a => by rw [map_neg]; exact neg_mem (h a)⟩
  | add _ _ _ _ h h' =>
    filter_upwards [h, h'] with _ h h' s D pr k
    obtain ⟨v, m, h⟩ := h s D pr k
    obtain ⟨v', m', h'⟩ := h' s D pr k
    exact ⟨v + v', add_mem m m', fun a => by rw [map_add]; exact add_mem (h a) (h' a)⟩
  | mem _ h =>
    obtain ⟨F, ex, ⟨S₀, θ, P, m₀, pole, sel, val⟩, S, U, φ, m, ker, rfl⟩ := h
    obtain ⟨V, hV⟩ := exists_factor (p := p) φ
    filter_upwards [lev_ge K m₀.2, lev_ge K m.2, lev_unr K ex.fixed] with N l₀ l unr hx D pr k
    let t : Term 𝔤.X (lev K N) := ⟨F, ex, unr, S, l, U, V, triv_of_ker (X := 𝔤.X.above ex.le) ker, fun q => φ q.out⟩
    obtain ⟨Θ, lim⟩ := DeterminantLimit.exists_lim ex.fixed (t.st D) (.of_forall fun m => pole (t.lv (D.T' m)) ⟨l₀.trans (D.le' m).1, (D.le' m).2⟩)
    obtain ⟨pΘ, h⟩ := t.selmer D hx pr l₀ sel lim
    refine ⟨_, h k, fun a => Submodule.subset_span ⟨t, S₀, _, _, l₀, val a, DeterminantLimit.lim_map ex.fixed (t.st D) lim (mem a), (prim_map _).2 pΘ, congrArg₂ Prod.mk ?_ ?_⟩⟩
    · exact congrArg (ind K) (funext fun g => congrArg (· * _) (hV _).symm)
    · rw [map_sub, UltraRing.map_algebraMap, ← (t.log_xi D hx pr (mem a)).2, hm.unr]
      exact congrArg (· - _) (lg_amap_eq_map_lg t.pg pΘ _).symm

theorem stage [Finite J] (hx : Small S₀ x) (l : 𝔤.X ≤ S₀) (m : Mod S₀ S) {U : OpenSubgroup S.LevelClassGroup} (tr : Triv 𝔤.X U) {𝔞 : J → Ideal R}
    (H : ∀ k, virtualCharacter U ∈ induced K 𝔤.X.set (𝔤.IsFinal j mem x (𝔞 k))) {a θ} (hθ : 𝔤.IsEigen S₀ (x.map (mem a)) θ) :
    Star ((⨅ k, 𝔞 k).map (mem a)) U (θ S) (Xi B 𝔤.t Ints.unr (x.map (mem a)) S) := by
  have : Fact (p ≠ 2) := ⟨by have := B.seven_le; omega⟩
  have := hm.finite
  obtain ⟨N, (le : S ≤ lev K N), hN⟩ := ((lev_ge K m.2).and (eventually_all.2 fun k => of_induced 𝔤 hm (H k))).exists
  have l₀ := m.1.trans le
  have sm := hx.mono l₀
  obtain ⟨T, v, γ, -, pr⟩ := exists_primitive B 𝔤.t j sm (sup_le (l.trans l₀) le) 𝔤.fixed
  replace pr := pr.of_push
  obtain ⟨lT, dn⟩ := Good.vis (𝔟 := ((⨅ k, 𝔞 k).map (mem a)).map (algebraMap O _)) (U := U) (hx.map (mem a)) m hθ v le
  refine (dn ?_).fixed (hx.map (mem a)) m hθ (lev_fixed N) (l.trans m.1) tr
  obtain ⟨D, rfl⟩ := exists_setup 𝔤.field ⟨l.trans l₀, lev_fixed N⟩ lT
  let t : Term 𝔤.X (lev K N) := ⟨K, ⟨le_rfl, 𝔤.field, 0, fun _ h => pow_mem h _⟩, fun _ _ => inf_le_right, S, le, U, U, tr, 1⟩
  have tr' : Triv 𝔤.X (raise (le.trans lT) U) := t.triv' lT
  have pb (b : I) : IsPrimitive (Xi B 𝔤.t Ints.unr (x.map (mem b)) D.T) := by
    obtain ⟨u, c, -, -, -, e⟩ := tr'.xi B (D.mod.1.trans lT) (sm.mono lT) 𝔤.t j (mem b)
    have : IsPrimitive (measureRingMap (mem b) _) := (isPrimitive_mapCoeff _).2 pr
    rw [e, hm.unr] at this
    exact ((isPrimitive_mul (p := p)).1 this).2
  obtain ⟨P, pole⟩ := hθ.pole
  obtain ⟨Θ, lim⟩ := DeterminantLimit.exists_lim 𝔤.field D.st (.of_forall fun m => pole (D.T' m) ⟨l₀.trans (D.le' m).1, (D.le' m).2⟩)
  have pΘ := (t.selmer D (sm.map (mem a)) (pb a) l₀ hθ.res lim).1
  have px := t.prim D (sm.map (mem a)) (pb a)
  have key (k : D.𝒢.Λ) {w} (h : (virtualCharacter U, w) ∈ pairs 𝔤 D k (x.map (mem a))) : w ∈ ((⨅ k, 𝔞 k).map (mem a)).map (algebraMap O _) := by
    obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty J
    · rw [iInf_of_empty, Ideal.map_top, Ideal.map_top]; trivial
    choose v hv ev using fun i => hN i sm D pr k
    have e (i' : J) : v i' = v i := by
      have := flat_iInf fun b => ultra_ker (mem b) (x := v i' - v i) (by rw [map_sub, pairs_eq 𝔤 D k (sm.map _) (pb b) (ev i' b) (ev i b), sub_self])
      rwa [show ⨅ b, RingHom.ker (mem b) = ⊥ from eq_bot_iff.2 fun r h => hm.inj r (Ideal.mem_iInf.1 h), Ideal.map_bot, Ideal.mem_bot, sub_eq_zero] at this
    rw [pairs_eq 𝔤 D k (sm.map _) (pb a) h (ev i a), Ideal.map_map,
      show (algebraMap O (UltraRing O)).comp (mem a) = (UltraRing.map (mem a)).comp (algebraMap R _) from rfl, ← Ideal.map_map]
    exact Ideal.mem_map_of_mem _ (flat_iInf fun i' => e i' ▸ hv i')
  have st := star_of_pushLog_sub_mem (𝒢 := D.𝒢) (π := t.π lT) (ν := t.ν D.T) (U := t.W lT) t.pg
    (ContinuousMonoidHom.ext ((toCl_surjective _ _).forall.2 (low_toCl (le_refl D.T)))) pΘ ((prim_map (algebraMap O (UltraRing O))).2 px)
    fun k => key k (Submodule.subset_span ⟨t, S₀, θ, Θ, l₀, hθ.values, lim, pΘ, congrArg₂ Prod.mk (ind_one_mul_virt_eq_virt U).symm (congrArg (_ - ·) (lg_amap_eq_map_lg t.pg px _))⟩)
  exact ⟨le.trans lT, D.T', Θ, D.st, lim, st.congr le_rfl ((sim_equivalence (p := p) _).refl _)
    ((sim_equivalence (p := p) _).symm (tr'.xi B (D.mod.1.trans lT) ((sm.map (mem a)).mono lT) 𝔤.t Ints.unr (algebraMap O (UltraRing O))))⟩

end ArtinAllFields.EF.MC.CharacterRelations
