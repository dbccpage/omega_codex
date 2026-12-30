import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.PolarParts.LinearPart
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.PolarParts.SecondKindPullback
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.PolarParts.ExplicitNumerator
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.PolarParts.SymbolFractions
noncomputable section
open NumberField Filter Topology Set Asymptotics ComplexEmbedding
open scoped Matrix
open ArtinSoluble.C.Rec (Disc)
namespace ArtinSoluble.Z.K.ResidueDiscCover.PolarPartNumerator
open CMTypeData.TowerAvatar
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n n' : Type} [Fintype n] [Fintype n']
  {𝔾 : Grp k p} {Y : CoverType 𝔾 X.ι X.Φ X.conn} {ev : AuxiliaryCoverData 𝔾} {r : ℕ}
  {V : Set (n × X.Φ → ℂ)} {U : Set (n → Af k)} {G u : (n × X.Φ → ℂ) → ℂ} {F F' : (n → Af k) → ℂ_[p]} {κ : ℂ_[p]} {w : n → Af k}

theorem exists_ringHom_padicEmb_algebraMap (ι : ℂ →+* ℂ_[p]) (σ : k →+* ℂ) : ∃ e : Af k →+* ℂ_[p], padicEmb ι σ = e ∧ ∀ x, e (algebraMap k _ x) = ι (σ x) := by
  obtain ⟨w, h, -⟩ := existsUnique_induces ι σ
  obtain ⟨e, -, a, -, b⟩ := padicEmb_spec h
  exact ⟨e.comp (Ad.ev w), funext b, a⟩

variable (X) in
def bar (j : n × X.Φ) (w : n → Af k) : ℂ_[p] := padicEmb X.ι (conjugate j.2.1) X.b.val * padicEmb X.ι (conjugate j.2.1) (w j.1)

theorem IsSecondKindAvatar.translate_bar {j} (o : IsSecondKindAvatar X V U G (fun z => star (z j)) F κ) (w) : ∀ᶠ l in fl X w, IsSecondKindAvatar X ((emb X.Φ l + ·) ⁻¹' V) ((w + ·) ⁻¹' U)
    (fun z => G (emb X.Φ l + z) - star (emb X.Φ l j)) (fun z => star (z j)) (fun x => F (w + x) - κ * bar X j w) κ := by
  refine o.translate (by simp) (Λ := fun w => κ * bar X j w)
    ((((Ad.continuous_padicEmb _ _).comp (continuous_apply j.1)).const_mul _).const_mul _) (fun y => congrArg (κ * ·) ?_) w
  obtain ⟨e, a, b⟩ := exists_ringHom_padicEmb_algebraMap X.ι (conjugate j.2.1)
  rw [bar, a, ← map_mul]
  exact (congrArg e (Units.mul_inv_cancel_left ..)).trans (b _)

theorem IsSecondKindAvatar.near_zero {j} (o : IsSecondKindAvatar X V U G (fun z => star (z j)) F κ) (h0 : 0 ∈ U) (z : G 0 = 0) : ∀ᶠ w in 𝓝 0, F w = κ * bar X j w := by
  obtain ⟨L, t, pe⟩ := o.reg.period
  filter_upwards [small t, o.ch.tube.isClopen.2.mem_nhds h0] with w s hw
  obtain ⟨l, hl, o'⟩ := (s.and (o.translate_bar w)).exists
  simpa [sub_eq_zero, z, pe 0 (by simpa using o.ch.mem (y := 0) (by simpa)) (emb X.Φ l) (by simpa using o'.ch.mem (y := 0) (by simpa)) (by simpa)]
    using o'.eq 0 (by simpa)

theorem germ (t : X.IsTube U) (h0 : 0 ∈ U) (l : X.IsLimit U F) : Germ X F := ⟨U, t, h0, limit_mono l inter_subset_left (eqOn_refl _ _)⟩

theorem IsSecondKindAvatar.germ (o : IsSecondKindAvatar X V U G u F κ) (h0 : 0 ∈ U) : Germ X F := PolarPartNumerator.germ o.ch.tube h0 o.lim

theorem common {I : Type} [Fintype I] {b : I → (n × X.Φ → ℂ) → ℂ} (c : Ch X V U) (h : ∀ i, Reg X V (b i)) :
    ∃ L, tors L = X.M n ∧ IsAff L V ∧ ∀ i ∈ Finset.univ, IsReg L V (b i) := by
  induction (Finset.univ : Finset I) using Finset.cons_induction with
  | empty => obtain ⟨L, t, c, e, -⟩ := c; exact ⟨L, t, ⟨_, c.pol, _, c.int.mem, e⟩, by simp⟩
  | cons i s _ ih =>
    obtain ⟨L, t, a, H⟩ := ih
    obtain ⟨L', t', r⟩ := h i
    have l := (lat r).inf (t'.trans t.symm)
    exact ⟨_, tors_inf' t' t, a.mono l inf_le_right, (Finset.forall_mem_cons ..).2 ⟨r.mono l inf_le_left, fun j m => (H j m).mono l inf_le_right⟩⟩

def act (A : Matrix n n' k) (x : n' → 𝔾.G) (i : n) : 𝔾.G := ∑ j, algebraMap k (Af k) (A i j) • x j

theorem act_nat [DecidableEq n] (m : ℕ) (x : n → 𝔾.G) : act (m : Matrix n n k) x = m • x := by
  ext i; simp [act, Matrix.natCast_apply, apply_ite, Nat.cast_smul_eq_nsmul]

theorem mat_nat [DecidableEq n] (m : ℕ) (z) : mat X (m : Matrix n n k) *ᵥ z = m • z := by
  ext i; simp [mat_apply, Matrix.natCast_apply, apply_ite]

theorem isBigO_comp_mulVec (h : G =O[𝓝 0] (‖·‖ ^ r)) (A : Matrix n n' k) : (fun z => G (mat X A *ᵥ z)) =O[𝓝 0] (‖·‖ ^ r) :=
  let f := (mat X A).mulVecLin.toContinuousLinearMap
  (h.comp_tendsto (f.continuous.tendsto' 0 0 f.map_zero)).trans ((f.isBigO_id _).norm_norm.pow r)

variable (h : IsUnif X Y ev)
include h

theorem ev_congr (t : X.IsTube U) (h0 : 0 ∈ U) (l : X.IsLimit U F) (e : EqOn F F' U) : ev n F = ev n F' := by
  have g : Germ X (F' - F) := germ t h0 (limit_mono (limit_const t 0) le_rfl fun x hx => by simp [e hx])
  rw [← add_sub_cancel F F', h.add (germ t h0 l) g, left_eq_add]
  exact funext fun x => norm_le_zero_iff.1 (h.bound g t h0 (fun y hy => by simp [e hy.1]) x)

theorem ev_act (g : Germ X F) (A : Matrix n n' k) : ev n' (fun y => F (A.map (algebraMap k _) *ᵥ y)) = fun x => ev n F (act A x) :=
  funext (h.comap g A)

theorem ev_pts (t : X.IsTube U) (h0 : 0 ∈ U) (l : X.IsLimit U F) (a) : ev n F (pts X Y a) = F a.1 := by
  have := h.comap (germ (t.translate a.1) (t.add_mem h0 a.2) (l.translate a.1)) (0 : Matrix n n k) 0
  rw [← add_zero (pts X Y a), ← h.shift t h0 l]
  simpa [h.const, add_comm, ← Pi.zero_def] using this.symm

theorem exists_hom (c : Ch X V U) (hw : w ∈ U) : ∃ E : natAlg (X.M n) V →+* (𝔾.ProductDisc n).hol,
    (∀ G, (E G).1 = ev n fun x => X.padicAvatar₂ G.1 (w + x)) ∧ (∀ c, (E (algebraMap ℂ _ c)).1 = fun _ => X.ι c) ∧
      ∀ G G', EqOn G.1 G'.1 V → E G = E G' := by
  have T := c.tube.translate w
  have h0 : 0 ∈ (· + w) ⁻¹' U := by simpa
  obtain ⟨L, t, c, rfl, rfl⟩ := c
  have l (G : natAlg (X.M n) c.gen) := (CMTypeData.isLimit_tube_avatar t c G.2).translate w
  have g (G) := germ T h0 (l G)
  choose e e1 e2 e3 using fun x => CMTypeData.exists_hom_eq_avatar t c (x := x + w)
  have co (a) := (ev_congr h T h0 (l (algebraMap ℂ _ a)) fun x hx => (e1 x hx _).symm.trans (e2 x hx a)).trans (h.const (X.ι a))
  simp only [add_comm w]
  refine ⟨.mk' ⟨⟨fun G => ⟨_, h.mem (g G)⟩, Subtype.ext ((co 1).trans (by rw [map_one]; rfl))⟩, fun a b => Subtype.ext ?_⟩
    fun a b => Subtype.ext ?_, fun _ => rfl, co, fun a b k => Subtype.ext (ev_congr h T h0 (l a) fun x hx => ?_)⟩
  · refine .trans (ev_congr h T h0 (l (a * b)) fun x hx => ?_) (h.mul (g a) (g b)); simp only [Pi.mul_apply, ← e1 x hx, map_mul]
  · refine .trans (ev_congr h T h0 (l (a + b)) fun x hx => ?_) (h.add (g a) (g b)); simp only [Pi.add_apply, ← e1 x hx, map_add]
  · have := e3 x hx (a - b) fun z hz => sub_eq_zero.2 (k hz)
    rwa [map_sub, sub_eq_zero, e1, e1] at this

theorem IsSecondKindAvatar.ev_eq (o : IsSecondKindAvatar X V U G 0 F κ) (h0 : 0 ∈ U) : ev n F = ev n (X.padicAvatar₂ G) := by
  have o' := o.ch.on (isSecondKindIntegral_zero_iff_regular.1 o.reg)
  refine ev_congr h o.ch.tube h0 o.lim (EqOn.of_subset_closure ?_ o.lim.continuousOn o'.lim.continuousOn inter_subset_left
    (Dense.open_subset_closure_inter (dense_co (X := X)) o.ch.tube.isClopen.2))
  rintro _ ⟨m, y, rfl⟩; simp [o.eq y m, o'.eq y m]

theorem IsSecondKindAvatar.taylor (o : IsSecondKindAvatar X V U G u F κ) (h0 : 0 ∈ U) (hu : u = 0) (r : ℕ) (P : MvPolynomial (n × X.Φ) ℂ)
    (b : (fun z => G z - P.eval z) =O[𝓝 0] (‖·‖ ^ r)) : Sm Y r fun x => ev n F x - P.eval₂ X.ι (zco X Y x) := by
  subst hu
  rw [o.ev_eq h h0]
  obtain ⟨L', t', g⟩ := isSecondKindIntegral_zero_iff_regular.1 o.reg
  obtain ⟨L, t, c, rfl, rfl⟩ := o.ch
  have l := c.pol.lat.inf (t.trans t'.symm)
  obtain ⟨d, e1, e2⟩ := exists_down t (tors_inf' t t') l inf_le_left c
  exact h.taylor (tors_inf' t t') d (by simpa using (CMTypeData.co_mem_tube (tors_inf' t t') d 0).1 (by simpa [← e2])) (e1 ▸ g.mono l inf_le_right) r P b

set_option maxHeartbeats 600000 in
theorem IsSecondKindAvatar.quasi {j} (o : IsSecondKindAvatar X V U G (fun z => star (z j)) F κ) (h0 : 0 ∈ U) (b : G =O[𝓝 0] (‖·‖ ^ (r + 2))) :
    Sm Y (r + 2) fun x => ev n F x - κ * padicEmb X.ι (conjugate j.2.1) X.b.val * Y.q (conjugate j.2.1) (x j.1) := by
  classical
  have g := o.germ h0
  have rel {n' : Type} [Fintype n'] (A B C : Matrix n n' k) (a : k) (e : ∀ i, A j.1 i = a * B j.1 i + C j.1 i) :
      Sm Y (r + 2) fun x => ev n F (act A x) - (X.ι (conjugate j.2.1 a) * ev n F (act B x) + ev n F (act C x)) := by
    obtain ⟨V₀, U₀, c, z⟩ := exists_isChartFibreAndTube X n'
    have ad {V V' U U' G G' u u' F F'} (o : IsSecondKindAvatar (n := n') X V U G u F κ) (o' : IsSecondKindAvatar X V' U' G' u' F' κ) (z : 0 ∈ U) (z' : 0 ∈ U') (c) :
        ev n' (F + (fun _ => c) * F') = ev n' F + (fun _ => c) * ev n' F' := by
      have t := o'.ch.tube
      rw [h.add (o.germ z) (PolarPartNumerator.germ t z' ((limit_const t c).mul o'.lim)), h.mul (PolarPartNumerator.germ t z' (limit_const t c)) (o'.germ z'), h.const]
    have o1 := (o.pull c C).add (o.pull c B) (conjugate j.2.1 a)
    have := ((o.pull c A).add o1 (-1)).taylor h (by simp [z, h0]) (by
      ext z; simp [mat_apply, e, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; ring) (r + 2) 0 (by
      simpa only [map_zero, sub_zero] using (isBigO_comp_mulVec b A).add (((isBigO_comp_mulVec b C).add ((isBigO_comp_mulVec b B).const_mul_left _)).const_mul_left _))
    rw [ad (o.pull c A) o1 (by simp [z, h0]) (by simp [z, h0]), ad (o.pull c C) (o.pull c B) (by simp [z, h0]) (by simp [z, h0])] at this
    exact this.congr_left fun x => by simp [ev_act h g]; ring
  obtain ⟨l, l1, l2, l3⟩ := exists_lin (g := ev n F) (Y := Y) (r := r)
    (fun m => by simpa only [ev_act h g, act_nat] using h.mem ((o.pull o.ch (m : Matrix n n k)).germ (by simp [h0])))
    ((rel (Q 𝔾 : Matrix n n k) (1 : ℕ) (1 : ℕ) (Q 𝔾 - 1) fun i => by simp only [Matrix.natCast_apply]; split_ifs <;> simp).congr_left
      fun x => by simp only [act_nat, one_smul, map_sub, map_natCast, map_one]; ring)
  have lin (a : k) (x y : 𝔾.G) : l (fun _ => algebraMap k (Af k) a • x + y) = X.ι (conjugate j.2.1 a) * l (fun _ => x) + l fun _ => y := by
    refine sub_eq_zero.1 (tendsto_nhds_unique ((l2 _).sub (((l2 _).const_mul _).add (l2 _)))
      ((tendsto_sc (rel (.of fun _ => ![a, 1]) (.of fun _ => ![1, 0]) (.of fun _ => ![0, 1]) a (by simp)) ![x, y]).congr fun N => ?_))
    unfold sc act
    simp [Pi.smul_def, smul_comm (Q 𝔾 ^ N) (algebraMap k (Af k) a)]; ring
  have l0 : l (fun _ => 0) = 0 := by simpa using lin 1 0 0
  obtain ⟨c, hc⟩ := Y.rank (conjugate j.2.1) (.mk' (fun x => l fun _ => x) fun x y => by simpa using lin 1 x y)
    (Disc.IsMor.comp_mem (D := 𝔾.D) (φ := fun x (_ : n) => x) (fun i b => Disc.T_mem (ix k n i).2 b) l1) fun a x => by simpa [l0] using lin a x 0
  have e (x) : l x = c * Y.q (conjugate j.2.1) (x j.1) := by
    refine .trans (sub_eq_zero.1 (tendsto_nhds_unique ((l2 x).sub (l2 fun _ => x j.1))
      ((tendsto_sc (rel (1 : Matrix n n k) 0 (.of fun _ => (1 : Matrix n n k) j.1) 0 (by simp)) x).congr fun N => ?_))) (hc _)
    unfold sc act
    simp [Pi.smul_def, Matrix.one_apply, mul_sub]
  obtain ⟨m, m1, m2⟩ := (Ad.tendsto_factorial.eventually ((eventually_eq_zero_of_small l3).and ((Continuous.tendsto' (f := fun (a : Af k) (_ : n) => a * idem X.conn)
    (continuous_pi fun _ => continuous_mul_const _) 0 0 (by simp [Pi.zero_def])).eventually (o.near_zero h0 (b.eq_zero_imp.self_of_nhds (by simp)))))).exists
  have m3 := ev_pts h o.ch.tube h0 o.lim ⟨fun _ => (m.factorial : Af k) * idem X.conn, fun _ w (hw : w ∉ X.conn) =>
    show Ad.ev w (_ * _) = 0 by rw [map_mul, Ad.ev_idem, if_neg hw, mul_zero]⟩
  unfold pts at m3
  simp only [mul_smul, Y.supp] at m3
  obtain ⟨s, hs, -⟩ := exists_ringHom_padicEmb_algebraMap X.ι (conjugate j.2.1)
  rw [m3, m2, e, Y.q_smul, Y.q_v, if_neg (fun m => (X.type _).1 m j.2.2), bar, hs, map_mul, map_natCast] at m1
  refine l3.neg_left.congr_left fun x => mul_left_cancel₀ (Nat.cast_ne_zero.2 m.factorial_ne_zero) ?_
  rw [e, ← Y.supp (x j.1), Y.q_smul, hs]
  linear_combination -Y.q (conjugate j.2.1) (x j.1) * m1

variable {b : Fin (dim k n) → (n × X.Φ → ℂ) → ℂ}

theorem mem_ideal (c : Ch X V U) (h0 : 0 ∈ U) (rb : ∀ i, Reg X V (b i)) (rg : Reg X V G) (sy : (𝔾.ProductDisc n).IsSys fun i => ev n (X.padicAvatar₂ (b i)))
    (z : ∀ z ∈ V, (∀ i, b i z = 0) → G z = 0 ∧ LinearIndependent ℂ fun i => fderiv ℂ (b i) z) :
    ev n (X.padicAvatar₂ G) ∈ (𝔾.ProductDisc n).ideal fun i => ev n (X.padicAvatar₂ (b i)) := by
  classical
  obtain ⟨L, t, af, H⟩ := common c (b := Option.elim' G b) (Option.forall.2 ⟨rg, rb⟩)
  obtain ⟨g, rfl⟩ : ∃ g : Fr.RegularSubalgebra (X.M n) af, g.1.1 = G := ⟨⟨⟨_, (H none (by simp)).mem_natAlg t⟩, H none (by simp)⟩, rfl⟩
  obtain ⟨a, rfl⟩ : ∃ a : _ → Fr.RegularSubalgebra (X.M n) af, (fun i => (a (X.ord n i)).1.1) = b :=
    ⟨fun j => ⟨⟨_, (H (some ((X.ord n).symm j)) (by simp)).mem_natAlg t⟩, H (some ((X.ord n).symm j)) (by simp)⟩, by simp⟩
  obtain ⟨r, B, e⟩ := Fr.reg_zero af t g a fun x hx => by
    by_cases! n0 : ∃ j, (a j).1.1 x ≠ 0
    · exact Fr.sat_of_unit (j := n0.choose) (by exact Fr.isUnit_gm (F := Fr.toAnalyticGerm af hx (a _).1) n0.choose_spec) _
    obtain ⟨z1, z2⟩ := z x hx fun _ => n0 _
    have := (Fr.sp_eq (a := fun j => Fr.toAnalyticGerm af hx (a j).1) n0 ((linearIndependent_equiv (X.ord n)).1 z2)).ge
      (Fr.mem_spanRange_iff.2 ⟨_, (Fr.hadamard (Fr.toAnalyticGerm af hx g.1)).choose_spec.2⟩)
    exact ⟨0, by simpa [z1, Fr.mon, Fr.gr, Function.comp_def] using this⟩
  obtain ⟨E, e1, -, e3⟩ := exists_hom h c h0
  replace e1 (G) : (E G).1 = ev n (X.padicAvatar₂ G.1) := by simpa using e1 G
  simp only [← e1] at sy ⊢
  refine Disc.Sym.of_sat (G := fun i => E (B (X.ord n i)).1) (r := r) sy ?_
  rw [← (X.ord n).prod_comp, ← (X.ord n).sum_comp] at e
  simpa using e3 _ _ fun z hz => e ⟨z, hz⟩

theorem zco_mem_avatar_ideal (c : Ch X V U) (h0 : 0 ∈ U) (rb : ∀ i, Reg X V (b i)) (sy : (𝔾.ProductDisc n).IsSys fun i => ev n (X.padicAvatar₂ (b i)))
    (li : ∀ z ∈ V, (∀ i, b i z = 0) → LinearIndependent ℂ fun i => fderiv ℂ (b i) z)
    (tor : ∀ L, tors L = X.M n → ∃ m : ℕ, m ≠ 0 ∧ ∀ z ∈ V, (∀ i, b i z = 0) → m • z ∈ L) (j) :
    (zco X Y · j) ∈ (𝔾.ProductDisc n).ideal fun i => ev n (X.padicAvatar₂ (b i)) := by
  classical
  obtain ⟨L, t, af, -⟩ := common c rb
  obtain ⟨m, m0, hm⟩ := tor L t
  have v0 : 0 ∈ V := by simpa using c.mem (y := 0) (by simpa)
  obtain ⟨G, rg, hG⟩ := af.jets {0} (by simpa) (by simp) (fun _ z => z j / m) (fun _ _ => (analyticAt_pi_iff.1 analyticAt_id j).div_const) 2
  simp only [Finset.mem_singleton, forall_eq, sub_zero] at hG
  have o := c.on ⟨L, t, rg⟩
  have sm := (o.pull c (m : Matrix n n k)).taylor h (by simp [h0]) rfl 2 (.X j)
    ((isBigO_comp_mulVec hG (m : Matrix n n k)).congr_left fun z => by simp [mat_nat, m0])
  simp only [ev_act h (o.germ h0), act_nat, MvPolynomial.eval₂_X] at sm
  refine Disc.Sym.closed sy (Disc.ReciprocityFractions.smul_mem_hol _ (q_mem Y _ _)) fun ρ hρ ε hε => ?_
  obtain ⟨N, hN⟩ := (decay (r := 0) sm hρ hε).exists
  have o' := o.pull c ((m * Q 𝔾 ^ N : ℕ) : Matrix n n k)
  have := mem_ideal h o'.ch (by simp [h0]) (fun i => (rb i).subset inter_subset_left) (isSecondKindIntegral_zero_iff_regular.1 o'.reg) sy fun z hz e => ⟨by
    have l := nsmul_mem (hm z hz.1 e) (Q 𝔾 ^ N)
    rw [mat_nat, mul_nsmul, ← zero_add (_ • _), rg.periodic l v0 ((af.add_mem_iff l).2 v0)]
    simpa using hG.eq_zero_imp.self_of_nhds, li z hz.1 e⟩
  rw [← IsSecondKindAvatar.ev_eq h o' (by simp [h0]), ev_act h (o.germ h0)] at this
  refine ⟨_, Disc.ReciprocityFractions.lmul (Disc.ReciprocityFractions.cmem ((Q 𝔾 : ℂ_[p]) ^ N)⁻¹) this, fun x hx => le_of_eq_of_le ((norm_sub_rev _ _).trans (congrArg _ ?_)) (hN x hx)⟩
  have := Q_ne 𝔾
  simp only [Pi.mul_apply, act_nat, mul_smul, sc, zco, Pi.smul_apply, map_nsmul, nsmul_eq_mul, Nat.cast_pow]
  field_simp

end ArtinSoluble.Z.K.ResidueDiscCover.PolarPartNumerator
