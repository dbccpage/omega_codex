import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.FieldTowers.Termination
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
noncomputable section
namespace ArtinAllFields.EisensteinLadder.FieldTowers₂
open ArtinSoluble Gal
open PadicInt (toZMod)
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F K K' : Fld E} {S : F.Lev} {N G₀ : Subgroup (𝔾 p)} {γ : 𝔾 p → ℤ_[p]} {k : ℕ}
  {w : Place p}

theorem toZMod_eq_zero {x : ℤ_[p]} : toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]

structure Axis (S : F.Lev) (γ : 𝔾 p → ℤ_[p]) : Prop where
  deep : S.IsDeep
  hom : (fun g : F.G => γ g) ∈ S.homs ℤ_[p]
  alive : S.set ⊆ nonvanishingPlaces γ F
  star : ∀ w ∈ S, ∀ g ∈ w.D ⊓ F.G, toZMod (γ g) = 0

structure Node (F : Fld E) (γ : 𝔾 p → ℤ_[p]) (N : Subgroup (𝔾 p)) (K : Fld E) : Prop where
  le : K ≤ F
  wit : HasWildWitnesses K N
  onto : ∃ g ∈ K.G, γ g = 1

theorem Node.f1 (h : Node F γ N K) : K.F1 := fun w hw => (h.wit w hw).imp fun _ a => ⟨a.1, a.2.1⟩

structure Corner (F : Fld E) (γ : 𝔾 p → ℤ_[p]) (T : K.Lev) (ψ l : K.G → ZMod p) : Prop where
  deep : T.IsDeep
  alive : T.set ⊆ nonvanishingPlaces γ F
  hom : ψ ∈ T.homs (ZMod p)
  hom' : (fun g : K.G => toZMod (γ g)) ∈ T.homs (ZMod p)
  cont : Continuous l
  unram : ∀ w ∉ T, ∀ g : K.G, ↑g ∈ w.I → l g = 0
  mul : ∀ g h, l (g * h) = l g + l h + ψ g * toZMod (γ h)

theorem Corner.res {T : K.Lev} {ψ l} (h : Corner F γ T ψ l) (le : K' ≤ K) :
    Corner F γ (T.above le) (fun g => ψ (Fld.res le g)) fun g => l (Fld.res le g) :=
  ⟨deep_above h.deep le, h.alive, homs_res h.hom le, homs_res h.hom' le, h.cont.comp (Fld.res le).continuous, fun w hw _ hg => h.unram w hw _ hg,
    fun a b => h.mul (Fld.res le a) (Fld.res le b)⟩

namespace Axis
variable (X : Axis S γ)
include X

theorem add (le : K ≤ F) : IsAdd fun g : K.G => γ g := fun a b => X.hom.1 (Fld.res le a) (Fld.res le b)
theorem cont (le : K ≤ F) : Continuous fun g : K.G => γ g := (S.mem_homs_padic.1 X.hom).2.1.comp (Fld.res le).continuous
theorem red (le : K ≤ F) : (fun g : K.G => toZMod (γ g)) ∈ (S.above le).homs (ZMod p) :=
  homs_res (T := S) (ψ := fun g : F.G => toZMod (γ g)) ⟨fun a b => (congrArg toZMod (X.hom.1 a b)).trans (map_add _ _ _),
    fun g hg => (congrArg toZMod (X.hom.2 g hg)).trans (map_zero _)⟩ le
theorem wild (le : K ≤ F) (hw : w ∈ pPlaces p) (g : K.G) (hg : ↑g ∈ w.D) : toZMod (γ g) = 0 :=
  X.star w (S.isLevel.pPlaces_subset hw) g ⟨hg, le g.2⟩

theorem nonvanishingPlaces_subset (K : Fld E) : nonvanishingPlaces γ F ⊆ nonvanishingPlaces γ K := by
  rintro w ⟨g, hg, ne⟩
  obtain ⟨n, hn, -, h⟩ := K.G.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero g
  exact ⟨g ^ n, ⟨w.D.pow_mem hg.1 n, h⟩, ((X.add le_rfl).pow ⟨g, hg.2⟩ n).trans_ne (by simp [hn.ne', ne])⟩

theorem isStable_live : IsStable F.G (nonvanishingPlaces γ F) := fun a ha _ ⟨g, hg, ne⟩ =>
  ⟨a * g * a⁻¹, ⟨Place.conj_mem_D_smul.2 hg.1, (Place.Aux.conj_iff ha g).2 hg.2⟩, ((X.add le_rfl).conj ⟨a, ha⟩ ⟨g, hg.2⟩).trans_ne ne⟩

theorem rich_nonvanishingPlaces (h : Node F γ N K) : IsFrobeniusDense {v : K.Prime | v.place ∈ nonvanishingPlaces γ F} := by
  refine (isFrobeniusDense_univ.ne_one (S := S.above h.le) (X.add h.le).hom ((isClosed_singleton (x := (0 : ℤ_[p]))).preimage (X.cont h.le)) ?_ ?_).mono
    fun v hv => ⟨frob v, ⟨frob_mem v, h.le (frob v).2⟩, hv.2⟩
  · rintro g ⟨w, hw, hg⟩
    exact (S.mem_homs_padic.1 X.hom).2.2 w hw (Fld.res h.le g) hg
  obtain ⟨c, c1, -, c2, c3, -⟩ := K.exists_cyc
  obtain ⟨ca, cc, -⟩ := (S.above h.le).mem_homs_padic.1 (c1 _)
  obtain ⟨g, g1, g2, -⟩ := h.wit _ E.v_mem
  obtain ⟨a, ha, a1⟩ := h.onto
  rw [← c2, Ne, ← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.notMem_maximalIdeal] at g2
  obtain ⟨x, hx⟩ := g2.dvd (a := -c ⟨a, ha⟩)
  obtain ⟨y, hy⟩ := IsAdd.exists_smul (f := fun g : K.G => (c g, γ g)) (fun a b => Prod.ext (ca a b) (X.add h.le a b)) (cc.prodMk (X.cont h.le)) x g
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at hy
  refine ⟨⟨a, ha⟩ * y, (c3 _).1 (by rw [ca, hy.1]; linear_combination -hx), not_isOfFinOrder_of_isMulTorsionFree fun e => ?_⟩
  have : γ a + γ y = 0 := (X.add h.le ⟨a, ha⟩ y).symm.trans e
  simpa [a1, hy.2, X.wild h.le E.v_mem g g1] using congrArg toZMod this

theorem exists_full (h : Node F γ N K) {T : K.Lev} (deep : T.IsDeep) (al : T.set ⊆ nonvanishingPlaces γ F) :
    ∃ T', T ≤ T' ∧ T'.IsDeep ∧ T'.set ⊆ nonvanishingPlaces γ F ∧ T'.Full := by
  obtain ⟨T', le, d, new, l1⟩ := (X.rich_nonvanishingPlaces h).exists_level deep eventually_L1
  refine ⟨T', le, d, fun w hw => ?_, E.P_nonempty.imp fun w hw => ⟨hw, h.f1 w (E.P_subset hw)⟩,
    E.nonempty_Pbar.imp fun w hw => ⟨hw, h.f1 w (E.Pbar_subset_pPlaces hw)⟩, l1 T' le_rfl d⟩
  by_cases m : w ∈ T
  · exact al m
  rw [← X.isStable_live.smul_mem_iff (h.le (K.mover_mem w)), K.mover_smul]
  exact new _ (T'.prime_mem_primes.2 hw) (mt T.prime_mem_primes.1 m)

theorem corner (h : Node F γ N K) {T : K.Lev} (sub : S.above h.le ≤ T) (deep : T.IsDeep) (al : T.set ⊆ nonvanishingPlaces γ F) {ψ} (hψ : ψ ∈ T.homs (ZMod p))
    (van : ∀ w ∈ T, ∀ g : K.G, ↑g ∈ w.D → toZMod (γ g) = 0) : ∃ T' l, Corner F γ T' ψ l := by
  obtain ⟨T', le, d, al', full⟩ := X.exists_full h deep al
  have hc := Fld.Lev.homs_mono _ sub (X.red h.le)
  obtain ⟨l, l1, l2, l3⟩ := exists_corner h.f1 full.l1 (T.homs_mono le hψ) (T.homs_mono le hc) fun w _ => (em (w ∈ T)).imp (van w)
    fun m g hg => ⟨(T.mem_homs_zmod.1 hψ).2.2 w m g hg, (T.mem_homs_zmod.1 hc).2.2 w m g hg⟩
  exact ⟨T', l, d, al', T.homs_mono le hψ, T.homs_mono le hc, l1, fun w hw g hg => l2 g ⟨w, hw, hg⟩, l3⟩

theorem torsion (le : K ≤ F) {T : K.Lev} {ψ ψ' l} (C : Corner F γ T ψ l) (s : K.IsStep K' ψ') (hw : w ∈ pPlaces p) (ns : ¬ w.Split K.G K'.G)
    {K'' : Fld E} (le' : K'' ≤ K') (g : K.G) (hg : ↑g ∈ w.D ⊓ K''.G) (t : IsOfFinOrder (cl (w.D ⊓ K''.G) Set.univ g)) : l g = 0 := by
  obtain ⟨l, rfl⟩ := exists_extend l
  refine class_torsion_of_not_split (η := l) s hw ns (fun a ha b hb => (C.mul ⟨a, ha.2⟩ ⟨b, hb.2⟩).trans ?_)
    (((continuousOn_iff_continuous_restrict (s := K.G)).2 C.cont).mono fun _ h => h.2) le' hg t
  rw [X.wild le hw ⟨b, hb.2⟩ hb.1, mul_zero, add_zero]

theorem actsFreely (h : Node F γ N K') {T : K.Lev} {ψ l j} (C : Corner F γ T ψ l) (st : K.IsStep K' fun g => ψ g - j * toZMod (γ g))
    {s : K.G} (s1 : ψ s = 1) (s2 : toZMod (γ s) = 0)
    (tors : ∀ w ∈ pPlaces p, ∀ g : K.G, ↑g ∈ w.D ⊓ K'.G → IsOfFinOrder (cl (w.D ⊓ K'.G) Set.univ g) → l g = 0) : ActsFreely γ K K' := by
  have C' := C.res st.le
  obtain ⟨T', le, d, al, full⟩ := X.exists_full h C'.deep C'.alive
  obtain ⟨ca, cc, cu⟩ := (Fld.Lev.mem_homs_zmod _).1 C'.hom'
  obtain ⟨i, rfl⟩ : (2 : ZMod p) ∣ j := (Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; exact F.odd)).isUnit.dvd
  have hm : (fun g : K'.G => l (Fld.res st.le g) - i * toZMod (γ g) ^ 2) ∈ (T.above st.le).homs (ZMod p) := by
    refine (Fld.Lev.mem_homs_zmod _).2 ⟨fun a b => ?_, C'.cont.sub (continuous_const.mul (cc.pow 2)), fun w hw g hg => ?_⟩
    · have : ψ (Fld.res st.le a) = 2 * i * toZMod (γ a) := sub_eq_zero.1 ((st.ker (Fld.res st.le a)).1 a.2)
      rw [C'.mul, ca, this]; ring
    · rw [C'.unram w hw g hg, cu w hw g hg]; ring
  obtain ⟨η, hη, e⟩ := BaseChange₃.exists_lift full (Fld.Lev.homs_mono _ le hm) fun w hw nd g hg t => by
    have hw := (d w hw).resolve_right nd
    rw [tors w hw (Fld.res st.le g) ⟨hg, g.2⟩ t, X.wild h.le hw g hg]; ring
  refine ⟨T', d, al.trans (X.nonvanishingPlaces_subset K'), η, hη, s, s.2, fun a b hb => toZMod_eq_zero.1 ?_⟩
  have e : ∀ g, toZMod (η g) = l (Fld.res st.le g) - i * toZMod (γ g) ^ 2 := congrFun e
  have e1 : toZMod (γ b) = toZMod (γ a) := by rw [hb]; exact IsAdd.conj (f := fun g : K.G => toZMod (γ g)) C.hom'.1 s (Fld.res st.le a)
  have e2 := congrArg l (show Fld.res st.le b * s = s * Fld.res st.le a from Subtype.ext (eq_mul_inv_iff_mul_eq.1 hb))
  rw [C.mul, C.mul, s1, s2, show (Fld.res st.le a : 𝔾 p) = a from rfl] at e2
  rw [map_sub, map_sub, e, e, e1]
  linear_combination e2

theorem fan (h : Node F γ N K) {T : K.Lev} {ψ l} (C : Corner F γ T ψ l) (indep : ∀ j, ∃ g : K.G, ψ g - j * toZMod (γ g) ≠ 0)
    (tors : ∀ w ∈ pPlaces p, ∀ g : K.G, ↑g ∈ w.D → IsOfFinOrder (cl (w.D ⊓ K.G) Set.univ g) → ψ g = 0)
    (wit : ∀ w ∈ pPlaces p, ∃ g : K.G, ↑g ∈ w.D ∧ K.σ g ≠ 0 ∧ ↑g ∈ N ∧ ψ g = 0)
    (next : ∀ j K', (K.IsStep K' fun g => ψ g - j * toZMod (γ g)) → Node F γ N K' → Purged S k K K' ∧ Descends S γ G₀ k K' ∧
      ∀ w ∈ pPlaces p, ∀ g : K.G, ↑g ∈ w.D ⊓ K'.G → IsOfFinOrder (cl (w.D ⊓ K'.G) Set.univ g) → l g = 0) : Descends S γ G₀ k K := by
  obtain ⟨c, hc⟩ : ∃ c : K.G → ZMod p, ∀ g : K.G, toZMod (γ g) = c g := ⟨_, fun _ => rfl⟩
  have ca : IsAdd c := funext hc ▸ C.hom'.1
  have pa : IsAdd ψ := C.hom.1
  have surj : ∀ x y, ∃ g : K.G, ψ g = x ∧ toZMod (γ g) = y := fun x y => by
    obtain ⟨a, ha⟩ : ∃ a, c a = 1 := let ⟨a, ha, e⟩ := h.onto; ⟨⟨a, ha⟩, by rw [← hc, e, map_one]⟩
    obtain ⟨g, hg⟩ := indep (ψ a)
    obtain ⟨z, hz⟩ := hg.isUnit.dvd (a := x - y * ψ a)
    rw [hc] at hz
    refine ⟨g ^ z.val * a ^ (y - z * c g).val, ?_, ?_⟩
    · rw [pa, pa.pow_val, pa.pow_val]; linear_combination -hz
    · rw [hc, ca, ca.pow_val, ca.pow_val, ha]; ring
  have wit' : ∀ j, ∀ w ∈ pPlaces p, ∃ g : K.G, ↑g ∈ w.D ∧ K.σ g ≠ 0 ∧ ↑g ∈ N ∧ ψ g - j * toZMod (γ g) = 0 := fun j w hw =>
    (wit w hw).imp fun g a => ⟨a.1, a.2.1, a.2.2.1, by rw [a.2.2.2, X.wild h.le hw g a.1]; ring⟩
  have : ∀ j, ∃ K', K.IsStep K' fun g => ψ g - j * toZMod (γ g) := fun j =>
    mk_step (ψ := fun g => ψ g - j * toZMod (γ g)) C.deep (Submodule.sub_mem _ C.hom (Submodule.smul_mem _ j C.hom')) (Function.ne_iff.2 (indep j))
      (fun w hw g hg t => by rw [tors w hw g hg t, X.wild h.le hw g hg]; ring) fun w hw => (wit' j w hw).imp fun _ a => ⟨a.1, a.2.1, a.2.2.2⟩
  choose L st using this
  have node : ∀ j, Node F γ N (L j) := fun j => by
    have le := (st j).le.trans h.le
    obtain ⟨g, g1, g2⟩ := surj j 1
    have u := g2.trans_ne one_ne_zero
    rw [Ne, ← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.notMem_maximalIdeal] at u
    obtain ⟨x, hx⟩ := u.exists_left_inv
    obtain ⟨y, hy⟩ := (X.add le).exists_smul (X.cont le) x ⟨g, ((st j).ker g).2 (by rw [g1, g2]; ring)⟩
    exact ⟨le, (wit_iff_of_isStep (st j)).2 (wit' j), y, y.2, hy.trans hx⟩
  have nx := fun j => next j _ (st j) (node j)
  obtain ⟨s, s1, s2⟩ := surj 1 0
  refine .fan ψ L st (fun j => (nx j).1) (fun j => ⟨(node j).onto, fun w hw g hg => ((st j).ker ⟨g, hg.2⟩).2 ?_⟩)
    (fun j => X.actsFreely (node j) C (st j) s1 s2 (nx j).2.2) fun j => (nx j).2.1
  exact (T.mem_homs_zmod.1 (Submodule.sub_mem _ C.hom (Submodule.smul_mem _ j C.hom'))).2.2 w (fun m => hw (X.nonvanishingPlaces_subset K (C.alive m))) _ hg.1

theorem aux_fan (hN : IsGalPExt p F.G N) (h : Node F γ N K)
    (next : ∀ K' ψ, K.IsStep K' ψ → (∀ w ∈ S.set, IsAdvancingStep F K K' N w) → Node F γ N K' → Descends S γ G₀ k K') : Descends S γ G₀ k K := by
  have deep := deep_above X.deep h.le
  obtain ⟨u, hu, fr, L, ψ, s, lev, ram, wit, adv, -, recip⟩ := exists_auxiliary_step_adv hN h.le h.wit (S.above h.le) (A := S.set) (S.isLevel.stable.mono h.le)
    (fun _ => id) deep (X.rich_nonvanishingPlaces h)
  have van := recip _ (X.red h.le) fun v hv g hg => X.star v.place ((S.above h.le).mem_primes.1 hv) g ⟨hg, h.le g.2⟩
  obtain ⟨T, l, C⟩ := X.corner h (Fld.Lev.le_add _ u.place) (deep.of_deepLE (Fld.Lev.deepLE_add _ fr.deep))
    (by rintro w (hw | ⟨g, hg, rfl⟩); exacts [X.alive hw, X.isStable_live g (h.le hg) _ hu]) lev
    (by rintro w (hw | ⟨g, hg, rfl⟩); exacts [fun g hg => X.star w hw g ⟨hg, h.le g.2⟩, IsAdd.van_smul (ψ := fun g : K.G => toZMod (γ g)) (X.red h.le).1 van ⟨g, hg⟩])
  refine X.fan h C (fun j => ?_) s.torsion ((wit_iff_of_isStep s).1 wit) fun j K' st node => ?_
  · obtain ⟨g, hg, ne⟩ := SetLike.not_le_iff_exists.1 ram
    exact ⟨⟨g, hg.2⟩, by rwa [van ⟨g, hg.2⟩ (u.place.I_le_D hg.1), mul_zero, sub_zero, Ne, ← s.ker]⟩
  have adv' : ∀ w ∈ S.set, IsAdvancingStep F K K' N w := fun w hw => (adv w hw).congr (Subgroup.ext fun g => and_congr_right fun hg => by
    have : g ∈ K.G → (g ∈ K'.G ↔ g ∈ L.G) := fun m => by rw [st.ker ⟨g, m⟩, s.ker ⟨g, m⟩, X.star w hw g ⟨hg, h.le m⟩, mul_zero, sub_zero]
    exact ⟨fun a => (this (st.le a)).1 a, fun a => (this (s.le a)).2 a⟩)
  exact ⟨fun w hw t un => ((adv' w hw).tame t un).elim, next K' _ st adv' node,
    fun w hw => X.torsion h.le C st hw ((adv' w (S.isLevel.pPlaces_subset hw)).wild hw) le_rfl⟩
end Axis
end ArtinAllFields.EisensteinLadder.FieldTowers₂
