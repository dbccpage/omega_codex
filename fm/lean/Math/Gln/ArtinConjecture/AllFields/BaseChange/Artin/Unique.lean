import Gln.ArtinConjecture.AllFields.BaseChange.Artin.UniqueRaise
import Gln.ArtinConjecture.AllFields.BaseChange.ConicCount.Main
import Gln.ArtinConjecture.AllFields.BaseChange.VanishingOrder.Main
noncomputable section
namespace ArtinAllFields.BaseChange₃
open ArtinSoluble Iwasawa Fld IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T : F.Lev} {n : ℕ} {O R : Type} [CommRing O] [IsCoef p O]
  [CommRing R] [IsLocalRing R] {Th : Theory E O}

namespace UniversalTwistPairs
variable {V : F.Lev} {W : Type} [CommRing W] [IsCoef p W]

theorem exists_moves (hS : S.Full) : ∃ ψ ∈ S.homs ℤ_[p], ∃ g, F.ε g = 1 ∧ bar ψ g ≠ 0 := by
  by_contra! H
  obtain ⟨c, hc, su, -, ker, -⟩ := F.exists_cyc
  obtain ⟨γ, hγ⟩ := su 1
  have lin {η} (m : η ∈ S.homs ℤ_[p]) (g k : F.G) (a : ℕ) : η (g / γ ^ a / k ^ p) = η g - a * η γ - p * η k := by
    obtain ⟨f, e⟩ := S.mem_homs_iff.1 m
    simp only [e, map_div, map_pow, toAdd_div, toAdd_pow, nsmul_eq_mul]
  have p0 : (p : ℤ_[p]) ≠ 0 := NeZero.ne _
  have dv (j : ℕ) : ∀ η ∈ S.homs ℤ_[p], η γ = 0 → ∀ g, (p : ℤ_[p]) ^ j ∣ η g := by
    induction j with
    | zero => simp
    | succ j ih =>
      intro η m z g
      have d (g) : (p : ℤ_[p]) ∣ η g := by
        obtain ⟨b, e⟩ := Ideal.mem_span_singleton.1 ((c g).appr_spec 1)
        obtain ⟨k, rfl⟩ := su b
        have := H η m _ ((ker _).1 ((lin (hc S) g k ((c g).appr 1)).trans (by rw [hγ]; linear_combination e)))
        rw [bar, lin m] at this
        exact Lev.Sd.p_dvd (by simpa [z] using this)
      choose ξ e using d
      rw [e, pow_succ']
      exact mul_dvd_mul_left _ (ih ξ ⟨fun a b => mul_left_cancel₀ p0 (by rw [mul_add, ← e, ← e, ← e, m.1]),
        fun a k => mul_left_cancel₀ p0 (by rw [← e, m.2 a k, mul_zero])⟩ (mul_left_cancel₀ p0 (by rw [← e, z, mul_zero])) g)
  have := LinearMap.finrank_le_finrank_of_injective (f := (LinearMap.proj γ).comp (S.homs ℤ_[p]).subtype)
    ((injective_iff_map_eq_zero _).2 fun η z => Subtype.ext (funext fun g => PointAux.eq_zero (p := p) fun j => dv j η η.2 z g))
  rw [Module.finrank_self] at this
  have := le_finrank_homs hS
  omega

theorem toTor_toTor (h : S ≤ T) (t) : T.toTor V n le_rfl (S.toTor T n le_rfl t) = S.toTor V n le_rfl t :=
  funext fun i => Lev.levelNormHom_levelNormHom S T V le_rfl le_rfl (fun _ m => h m.1) (t i)

namespace Raises
variable {ρ : Pt O (S.Tor (n + 1)) W} {ρ' : Pt O (T.Tor (n + 1)) W} (r : Raises Th ρ ρ')
include r

theorem trans (h : S ≤ T) {x : Pt O (V.Tor (n + 1)) W} (r' : Raises Th ρ' x) : Raises Th ρ x := by
  refine ⟨r.low, r'.up, fun w s g k i => ?_, by rw [← r.eq, ← r'.eq, pull_tri x (toTor_toTor h)]⟩
  by_cases m : w ∈ T
  · by_cases a : g ∈ F.G
    · rw [← T.levelNormHom_loc V le_rfl m a, ← Lev.torMap_emb, ← Pt.chr_pull, r'.eq]; exact r.unr w s g k i
    · rw [Lev.loc_of_not_mem_D _ fun h => a h.2, map_one, map_one]
  · exact r'.unr w m g k i

variable (P : Th.ComplexesTheorems) (hS : S.Large) (hT : T.Large) (d : S.DeepLE T)
include P hS hT

theorem map [PComplete p R] (f : W →+* R) : Raises Th (ρ.map f) (ρ'.map f) :=
  ⟨on_coef P hS r.low f, on_coef P hT r.up f, unr_map r.unr f, by rw [Pt.map_pull, r.eq]⟩

variable {𝔰 : Ideal (S.𝔸 O (n + 1))} {𝔱 : Ideal (T.𝔸 O (n + 1))} {θ₀ Θ : S.BoundedMeasures 𝔰} {θ : T.BoundedMeasures 𝔱}

theorem val_eq [PComplete p R] (low : IsLow Th θ Θ) (le : ρ.centre ≤ 𝔰) {f : W →+* R} {y : Pt O (T.Tor (n + 1) × V.LevelClassGroup) R} (e : y.fst = ρ'.map f) :
    Θ.val V (y.pull ((S.toTor T _ le_rfl).prodMap (.id _))) = θ.val V y :=
  low (x := ρ.map f) y (by rw [e]; exact r.map P hS hT f) (by rwa [centre_coef])

include d

theorem adm (hg : Minimal S.IsSeedPt ρ.centre) : Adm T (quots T ρ'.centre) V ↔ T ≤ V ∧ Adm S (quots S ρ.centre) V := by
  rw [r.centre P hS hT d.le, (ratios_upSeed (P.hypU hS) (P.hypU hT) d.le).2]
  simp only [Adm, Set.forall_mem_image, Spares, collides_down]
  refine ⟨fun a => ⟨a.1.le, d.trans a.1, fun 𝔭 m w v _ => ?_⟩,
    fun ⟨l, a⟩ => ⟨⟨l, fun w v t => a.1.deep w v fun s => t (d.le s)⟩, fun 𝔭 m w v t => a.2 𝔭 m w v fun s => t (d.le s)⟩⟩
  by_cases t : w ∈ T
  swap; exact a.2 m w v t
  refine general_spares (P.hypU hS) hg ?_ m
  obtain ⟨I, J, ne, e, -⟩ := m
  obtain ⟨i, hi, -⟩ := Finset.not_subset.1 fun k => ne (Finset.eq_of_subset_of_card_le k e.ge)
  obtain ⟨j, -, hj⟩ := Finset.not_subset.1 fun k => ne (Finset.eq_of_subset_of_card_le k e.le).symm
  by_contra! H
  refine r.free P hS hT d.le t (ne_of_mem_of_not_mem hi hj) fun g k => ?_
  rw [Lev.Sd.mem_ratios, map_sub, map_one, mapCoeff_of, map_sub, map_one, push_of]
  generalize S.glob i / S.glob j = χ
  exact Sheet.tors_le hg.1 (Ideal.subset_span ⟨_, χ.toMonoidHom.isOfFinOrder (H g k), rfl⟩)

variable (k₀ : Th.IsKatz θ₀) (k : Th.IsKatz θ) (low : IsLow Th θ Θ) (le : ρ.centre ≤ 𝔰) (le' : ρ'.centre ≤ 𝔱)
include k₀ k low le le'

theorem euler (i) (hV : T.DeepLE V) {w : Place p} (hw : w ∉ V) (a : Adm S (quots S ρ.centre) (V.add w)) {φ : F.G} (f : w.IsFrob F.G φ) :
    ∃ α : W, α - 1 ∈ maximalIdeal W ∧
    Associated (push W (Lev.lower (V.le_add w)) (expand θ₀ ρ i (V.add w))) ((1 - algebraMap W _ α * of W (V.toCl φ)) * expand θ₀ ρ i V) ∧
    Associated (push W (Lev.lower (V.le_add w)) (expand Θ ρ i (V.add w))) ((1 - (algebraMap W _ α * of W (V.toCl φ)) ^ 1) * expand Θ ρ i V) := by
  have nT : w ∉ T := fun m => hw (hV.le m)
  have nS : w ∉ S := fun m => nT (d.le m)
  have dp := a.1.deep w (V.mem_add_self w) nS
  have sp (𝔭 m) := a.2 𝔭 m w (V.mem_add_self w) nS
  obtain ⟨α, h1, hα⟩ := exists_roots P hS r.low nS f sp
  refine ⟨α i, h1 i, expand_euler P hS k₀ r.low le (d.trans hV) hw dp f sp h1 hα i,
    (Associated.of_eq ?_).trans ((eval_euler (d.trans hV).le nS f sp h1 (.inl rfl) i).mul_right _)⟩
  obtain ⟨y, e, e₀⟩ := exists_pair_up (T := V) r i (.id _)
  rw [Pt.map_id] at e₀
  rw [RingHom.id_comp] at e
  have eu := k.euler V hV w hw dp φ f y (by rw [e]; exact on_coef P hT r.up _) (by rwa [e, centre_coef])
  rw [e, (P.atLevel hT n).hecke_map _ _ r.up.near (on_coef P hT r.up _) w nT, (r.lowers P hS hT d.le).hecke r.up w nT, hα] at eu
  simp only [pow_one]
  rw [push_expand Θ r.low.near le i (d.trans hV).le, expand, e₀, snd_pull, Pt.pull_id, r.val_eq P hS hT low le e, ← eu,
    ← r.val_eq P hS hT low le ((fst_pull y (.id _) _).trans (y.fst.pull_id.trans e))]
  exact congrArg _ (pull_sq y fun _ => rfl)

variable (hg : Minimal S.IsSeedPt ρ.centre)
include hg

theorem hasLinks {i ψ} (hF : IsFrame T (quots T ρ'.centre) ψ (others ρ i)) (reg : T.IsRegularPt ρ'.centre) :
    HasLinks T (quots T ρ'.centre) ψ (others ρ i) (expand θ₀ ρ i) (expand Θ ρ i) := by
  refine hasLinks_of_points P hS r.low le d.le hF (fun _ _ => True)
    (fun U _ _ _ _ => by simpa only [and_true] using exists_level_large U hS.witness hS.witnessBar) fun V a L => ?_
  obtain ⟨x, r', -⟩ := exists_raises P hT L r.up a
  refine ⟨x, r.trans d.le r', fun R _ _ _ f y e att _ _ z => ?_⟩
  replace z := (r'.on_iff P hT L k le' reg a e att).1
    (((r.trans d.le r').on_iff P hS L k₀ le (general_regular hS hg) ((r.adm P hS hT d hg).1 a).2 e att).2 z)
  have e' : (y.pull ((T.toTor V _ le_rfl).prodMap (.id _))).fst = ρ'.map f := by rw [fst_pull, e, Pt.map_pull, r'.eq]
  have t : (y.pull ((T.toTor V _ le_rfl).prodMap (.id _))).pull ((S.toTor T _ le_rfl).prodMap (.id _)) = y.pull ((S.toTor V _ le_rfl).prodMap (.id _)) :=
    pull_tri y fun t => Prod.ext (toTor_toTor d.le t.1) rfl
  generalize y.pull ((T.toTor V _ le_rfl).prodMap (.id _)) = y' at e' t z
  have e'' := vary_fst y'
  rw [e', Pt.map_map] at e''
  rw [← t, Dbl, ← vary_pull_left, r.val_eq P hS hT low le e', r.val_eq P hS hT low le e'']; exact z

theorem dvdOver (red : ∀ V (h : T.DeepLE V), Reduces Θ 1 (d.le.trans h.le)) (h : T ≤ V) (hV : V.IsDeep) (inf : S.InfOrder T V)
    (hi : V.zeta ∉ fib V ℤ_[p]) : DvdOver θ₀ Θ V ρ := by
  have ad {U} (a : Adm T (quots T ρ'.centre) U) := ((r.adm P hS hT d hg).1 a).2
  have aV : Adm T (quots T ρ'.centre) V := by
    rw [r.centre P hS hT d.le, (ratios_upSeed (P.hypU hS) (P.hypU hT) d.le).2]
    exact ⟨hV.deepLE h, Set.forall_mem_image.2 fun 𝔭 m w a b => (collides_down _).not.2 (general_spares (P.hypU hS) hg (inf w a b) m)⟩
  have reg : T.IsRegularPt ρ'.centre := by
    rw [r.centre P hS hT d.le]
    exact isRegularPt_up (P.hypU hS) (P.hypU hT) _ hg.1.eis_le (general_regular hS hg) (ad ⟨.refl T, fun _ _ _ a b => (b a).elim⟩).2
  obtain ⟨ψ, hψ, mv⟩ := exists_moves hS.toFull
  have hF (i) : IsFrame T (quots T ρ'.centre) ψ (others ρ i) := ⟨hT, finite_quots _, fun _ m => (quots_free hT.toFull r.up.near.seed reg m).1,
    S.homs_mono d.le hψ, mv, fun U V h a b => (isFrame_others hS r.low.near (general_regular hS hg) hψ mv i).lower U V h (ad a) (ad b)⟩
  have s₀ (i) : IsSystem T (quots T ρ'.centre) (others ρ i) 1 (expand θ₀ ρ i) :=
    have s := isSystem_expand P hS k₀ r.low le i
    ⟨one_pos, fun U a => s.reduce U (ad a), fun U a w n b => s.euler U (ad a) w n (ad b)⟩
  have s₁ (i) : IsSystem T (quots T ρ'.centre) (others ρ i) 1 (expand Θ ρ i) := by
    refine ⟨one_pos, fun U a => (red U a.1).expand r.low.near le i, fun U a w n b φ f => ?_⟩
    obtain ⟨α, m, -, e⟩ := r.euler P hS hT d k₀ k low le le' i a.1 n (ad b) f
    refine ⟨_, e, Ideal.mem_sup_left (Ideal.mem_of_dvd _ ⟨-of W (U.toCl φ), ?_⟩ (Ideal.mem_map_of_mem _ m))⟩
    rw [map_sub, map_one]; ring
  exact dvdOver_of_good r.low.near le hS d.le hV hi hF aV (ad aV).2 (fun U a => reduces_of_isKatz k₀ (ad a).1) s₀ s₁ (tors_le_ker P hS r.low)
    fun i U a 𝔓 => dvdAt_of_links (hF i) (s₀ i) (s₁ i) (fun U a w n b φ f _ => r.euler P hS hT d k₀ k low le le' i a.1 n (ad b) f)
      (r.hasLinks P hS hT d k₀ k low le le' hg (hF i) reg) a
end Raises
end UniversalTwistPairs

theorem katzUnique (P : Th.ComplexesTheorems) : Th.KatzUnique := by
  intro F S T V hS hT h h' hV inf n 𝔰 𝔱 θ₀ θ k₀ k R _ _ y o c un t y₀ e o₀ c₀
  have r : UniversalTwistPairs.Raises Th y₀.fst y.fst := ⟨o₀, o, un, by rw [e, UniversalTwistPairs.fst_pull]⟩
  have d : S.DeepLE T := Lev.IsDeep.deepLE (fun w m => hV w (h' m)) h
  have sd := o.near.seed
  rw [r.centre P hS hT h] at c sd
  replace k₀ := UniversalTwistPairs.isKatz_restr k₀ c₀ o₀.near.seed
  replace k := UniversalTwistPairs.isKatz_restr k c sd
  obtain ⟨Θ, low, red⟩ := UniversalTwistPairs.exists_low P hS hT h o₀.near.seed k
  obtain ⟨𝔤, l, g⟩ := exists_general o₀.near.seed
  have hi := zeta_notMem hT h' fun w a b => (inf w a b).imp fun g k =>
    ⟨k.1, fun f => k.2 (by rw [← Lev.Sd.lower_toCl h]; exact (Lev.lower h).toMonoidHom.isOfFinOrder f)⟩
  have v := low y r le_rfl
  rw [← e] at v
  refine ((associated_of_points P hS o₀.near.seed g.1 l (h.trans h') hi (reduces_of_isKatz k₀ (hV.deepLE (h.trans h'))) (red V (hV.deepLE h'))
    (fun W _ _ ρ hρ e => ?_) y₀ o₀ le_rfl (by rwa [e, UniversalTwistPairs.snd_pull, Pt.pull_id])).trans (.of_eq v)).symm
  subst e
  obtain ⟨ρ', a, b, c, e, -⟩ := exists_raise P hS hT h hρ (isSeedPt_up (P.hypU hS) (P.hypU hT) h g.1
    fun i j lt w m _ k => r.free P hS hT h m lt.ne fun g m => Ideal.comap_mono l (k g m)).1
  exact UniversalTwistPairs.Raises.dvdOver ⟨hρ, a, b, c⟩ P hS hT d k₀ k low l (e.le.trans (Ideal.comap_mono l)) g red h' hV inf hi

end ArtinAllFields.BaseChange₃
