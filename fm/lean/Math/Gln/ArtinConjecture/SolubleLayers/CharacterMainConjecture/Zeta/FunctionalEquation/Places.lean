import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FunctionalEquation.Gauss
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.HeckeFunctionalEquation
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.Tate
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Places

noncomputable section
namespace ArtinSoluble.C.Mix.MixedFunctionalEquation
open Z Filter Topology Ultra
open PadicHodge (Qp Γ)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {t : Typ B} {K : LimitField p} {S T U I J : Set (Place p)} {χ ψ : Twist K}
  {X Y : ℕ → GQ → ℂ_[p]} {k : GQ → ℤ} {v : ℕ → QPlace}

theorem crit (t : Typ B) : t.Crit (t.Φ.indicator 1) := fun g => by by_cases h : g ∈ t.Φ <;> simp [h]

theorem wt_one (ht : t.Good) : t.Φ.indicator 1 1 + t.Φ.indicator 1 Qb.conj = (1 : ℤ) := by
  have := ht.conj_mem 1
  by_cases h : 1 ∈ t.Φ <;> simp_all

variable (t K U I) in
def vl (m : ℕ) : (GQ → ℂ_[p]) → ℂ_[p] := t.val (fixedGrp K) (sq U m) (sq I m)

theorem exists_lower (hU : IsLevel K U) {w} (hw : w ∈ U) (np : w ∉ pPlaces p) :
    ∃ V, U = V ∪ w.prime K ∧ IsLevel K V ∧ w ∉ V ∧ ∀ I, IsPrimeSet K I → w ∉ I → I ⊆ U → I ⊆ V := by
  have sub (I) (hI : IsPrimeSet K I) (n : w ∉ I) (s : I ⊆ U) : I ⊆ U \ w.prime K :=
    fun x hx => ⟨s hx, fun ⟨g, hg, e⟩ => n ((hI.stable.smul_mem_iff hg).1 (e ▸ hx))⟩
  exact ⟨_, (Set.diff_union_of_subset (by rintro _ ⟨g, hg, rfl⟩; exact hU.stable g hg w hw)).symm,
    ⟨hU.1.diff (w.isPrimeSet_prime _).1, sub _ (isLevel_pPlaces _).1 np hU.2⟩, fun h => h.2 (Place.mem_prime_self ..), sub⟩

variable (t K) in
structure Ctx where
  (S T : Set (Place p))
  χ : Twist K
  X : ℕ → GQ → ℂ_[p]
  ht : t.Good
  hK : t.Over K
  fixed : IsFixedField K.toSubgroup
  hS : IsLevel K S
  hT : IsLevel K T
  sub : S ⊆ T
  alg : Alg B (t.Φ.indicator 1) χ X
  deep : ∀ w ∈ T \ S, w.IsDeep K
  reg : ∀ w ∈ S \ pPlaces p, ¬ TrivOn (Mix.up χ) w.D

namespace Ctx
variable (E : Ctx t K)

structure Near (ψ : Twist K) (Y : ℕ → GQ → ℂ_[p]) : Prop where
  alg : Alg B (t.Φ.indicator 1) ψ Y
  eq : ∀ w ∈ E.S, ∀ g : K.toSubgroup, ↑g ∈ w.D → ψ g = E.χ g
  seq : ∀ᶠ m in NatHyperfilter, ∀ v ∈ sq E.S m, ∀ g ∈ v.D ⊓ fixedGrp K, Y m g = E.X m g

def Good (A : Dir p (Cl K.toSubgroup E.T) → PowerSeries (𝕌 p)) (V : ℕ → (GQ → ℂ_[p]) → ℂ_[p]) : Prop :=
  ∃ r, ∃ q₀ ≠ 0, ∀ l ∈ DirectionsTrivialOn K E.T E.S, ∃ q : PowerSeries (𝕌 p), q.constantCoeff = q₀ ∧
    ∀ ξ : Multiplicative ℤ_[p] →ₜ* (Qp p)ˣ, IsOfFinOrder ξ → ∀ ψ Y, E.Near ψ Y → HasLevelEventually K E.T Y → (∀ g, ψ g = E.χ g * ξ (l (toCl _ _ g))) →
      ∃ y, HasLim (fun m => V m (Y m)) y ∧ (.C r * (q * A l), y) ∈ PointsOnArcs.graph (emb (ξ (.ofAdd 1)).1 - 1)

def Bd (I : Set (Place p)) : Prop :=
  ∀ U, IsLevel K U → E.S ⊆ U → I ⊆ U → ∀ ψ Y, E.Near ψ Y → HasLevelEventually K U Y → ∃ y, HasLim (fun m => vl t K U I m (Y m)) y

variable {E} {A : Dir p (Cl K.toSubgroup E.T) → PowerSeries (𝕌 p)} {V V' : ℕ → (GQ → ℂ_[p]) → ℂ_[p]}

theorem Good.of_sub (h : E.Good A V) (e : ∀ ψ Y, E.Near ψ Y → HasLevelEventually K E.T Y → Tendsto (fun m => V' m (Y m) - V m (Y m)) NatHyperfilter (𝓝 0)) : E.Good A V' :=
  let ⟨r, q₀, n, h⟩ := h
  ⟨r, q₀, n, fun l hl => (h l hl).imp fun _ h => ⟨h.1, fun ξ f ψ Y a b c => (h.2 ξ f ψ Y a b c).imp fun _ h => ⟨h.1.of_sub (e ψ Y a b), h.2⟩⟩⟩

theorem Good.const (h : E.Good A V) {c z} (hc : HasLim c z) (e : ∀ ψ Y, E.Near ψ Y → HasLevelEventually K E.T Y → ∀ᶠ m in NatHyperfilter, c m * V m (Y m) = V' m (Y m)) :
    E.Good A V' := by
  obtain ⟨r, q₀, n, h⟩ := h
  refine ⟨z * r, q₀, n, fun l hl => (h l hl).imp fun _ h => ⟨h.1, fun ξ f ψ Y a b c => ?_⟩⟩
  obtain ⟨y, y1, y2⟩ := h.2 ξ f ψ Y a b c
  exact ⟨_, (hc.mul y1).congr (e ψ Y a b), by simpa only [map_mul, mul_assoc, Prod.mk_mul_mk] using mul_mem (PointsOnArcs.C_mem _ z) y2⟩

theorem Good.gauss (h : E.Good A V) {γ : ℕ → GQ →₀ WittSubring p} (hγ : ∀ᶠ m in NatHyperfilter, ∀ g ∈ (γ m).support, g ∈ fixedGrp K)
    (mass : ∀ᶠ m in NatHyperfilter, ‖(γ m).sum fun _ a => (a : ℂ_[p])‖ = 1) : E.Good A fun m x => ((γ m).sum fun g a => a * x g) * V m x := by
  obtain ⟨r, q₀, n, h⟩ := h
  obtain ⟨u₀, n', k⟩ := E.alg.exists_unit (T := E.T) E.fixed hγ mass
  refine ⟨r, _, mul_ne_zero n' n, fun l hl => ?_⟩
  obtain ⟨q, q1, q2⟩ := h l hl
  obtain ⟨u, u1, u2⟩ := k l
  refine ⟨u * q, by rw [map_mul, u1, q1], fun ξ f ψ Y a b c => ?_⟩
  obtain ⟨y, y1, y2⟩ := q2 ξ f ψ Y a b c
  obtain ⟨z, z1, z2⟩ := u2 ξ f ψ Y a.alg c
  exact ⟨_, z1.mul y1, by rw [mul_assoc, mul_left_comm, ← Prod.mk_mul_mk]; exact mul_mem z2 y2⟩

theorem step_deep (hI : IsPrimeSet K I) (sub : I ⊆ E.T) (hv : Place.ofSeq p v ∈ E.T \ E.S) (nI : Place.ofSeq p v ∉ I)
    (b : E.Bd I) (h : E.Good A (vl t K E.T I)) :
    E.Bd (I ∪ (Place.ofSeq p v).prime K) ∧ E.Good A (vl t K E.T (I ∪ (Place.ofSeq p v).prime K)) := by
  have np := mt (@E.hS.2 _) hv.2
  have ne := char_ne E.fixed np
  choose! γ c y γ1 y1 γ2 eq using fun m (h : (v m).char ≠ p) => E.ht.val_tame (isOpen_fixed E.fixed) h
  have hγ : ∀ᶠ m in NatHyperfilter, ∀ g ∈ (γ m).support, g ∈ fixedGrp K := ne.mono fun m h g hg => (γ1 m h hg).2
  have key (U) (hU : IsLevel K U) (s1 : E.S ⊆ U) (s2 : I ⊆ U) (m : Place.ofSeq p v ∈ U) (ψ Y) (n : E.Near ψ Y) (l : HasLevelEventually K U Y) :
      Tendsto (fun m => vl t K U (I ∪ (Place.ofSeq p v).prime K) m (Y m) - ((γ m).sum fun g a => a * Y m g) * vl t K U I m (Y m)) NatHyperfilter (𝓝 0) := by
    classical
    obtain ⟨V, rfl, hV, nV, sV⟩ := exists_lower hU m np
    have s2 := sV I hI nI s2
    obtain ⟨z, hz⟩ : ∃ z, HasLim (fun m => if Z.IsChar (fixedGrp K) (sq V m) (Y m) then vl t K V I m (Y m) else 0) z := by
      rcases NatHyperfilter.em fun m => Z.IsChar (fixedGrp K) (sq V m) (Y m) with l | l
      · exact (b V hV (sV _ E.hS.1 hv.2 s1) s2 ψ Y n l).imp fun _ h => h.congr (l.mono fun _ h => (if_pos h).symm)
      · exact ⟨0, HasLim.zero.congr (l.mono fun _ h => (if_neg h).symm)⟩
    obtain ⟨w, hw⟩ := exists_hasLim ((ne.and (n.alg.le_one E.fixed)).mono fun m h => norm_mul_le_of_le (wittSubring_le_integers (c m).2) (h.2 _ (y1 m h.1).2))
    have := (hasLim_zero_iff.2 (tendsto_sub_nhds_zero_iff.2 (tendsto_deep E.fixed np (E.deep _ hv)))).mul (hw.mul hz)
    rw [zero_mul] at this
    refine hasLim_zero_iff.1 (this.congr ?_)
    filter_upwards [ne, sq_add E.fixed hV.1 v, sq_add E.fixed hI v, sq_lev E.fixed hV, (sq_spec hI).subset (sq_spec hV.1) s2,
      ((sq_spec hV.1).not_mem v).1 nV, l, n.alg.alg, n.alg.near_one E.fixed] with m ne e1 e2 lev s nV l a pro
    simp only [vl, e1, e2]
    rw [eq m ne _ _ _ _ lev s nV (e1 ▸ l) a (crit t) fun g h => pro g h.2]
    split_ifs <;> ring
  refine ⟨fun U hU s1 s2 ψ Y n l => ?_, (h.gauss hγ (ne.mono γ2)).of_sub (key _ E.hT E.sub sub hv.1)⟩
  rw [Set.union_subset_iff] at s2
  obtain ⟨z, hz⟩ := b U hU s1 s2.1 ψ Y n l
  obtain ⟨w, hw⟩ := exists_hasLim (sum_le E.fixed hγ zero_le_one (n.alg.le_one E.fixed))
  exact ⟨_, (hw.mul hz).of_sub (key U hU s1 s2.1 (s2.2 (Place.mem_prime_self ..)) ψ Y n l)⟩

theorem step_tame (hI : IsPrimeSet K I) (sub : I ⊆ E.T) (hv : Place.ofSeq p v ∈ E.S \ pPlaces p) (nI : Place.ofSeq p v ∉ I)
    (h : E.Good A (vl t K E.T I)) : E.Good A (vl t K E.T (I ∪ (Place.ofSeq p v).prime K)) := by
  have ne := char_ne E.fixed hv.2
  choose! γ c y γ1 y1 _ eq using fun m (h : (v m).char ≠ p) => E.ht.val_tame (isOpen_fixed E.fixed) h
  obtain ⟨V, eV, hV, nV, sV⟩ := exists_lower E.hT (E.sub hv.1) hv.2
  obtain ⟨φ, φ1, φ2⟩ := (fieldSeq E.fixed).exists_frob v
  let P (m) := ∀ w ∈ primeOf (fixedGrp K) (v m), ∀ i ∈ fixedGrp K, i ∈ w.I → E.X m i = 1
  obtain ⟨f, z, hz, hf⟩ : ∃ f z, HasLim f z ∧ ∀ᶠ m in NatHyperfilter, (P m → f m * (1 - E.X m (φ m)) = 1) ∧ (¬ P m → f m = 0) := by
    refine (NatHyperfilter.em P).elim (fun u => ?_) fun u => ⟨_, _, .zero, u.mono fun _ h => by simp [h]⟩
    have l := (E.alg.lim φ φ2.1).const_sub 1
    have n : 1 - cc E.χ ⟨_, φ2.1⟩ ≠ 0 := fun e => E.reg _ hv fun g hg => by
      obtain ⟨a, ha, e⟩ := φ2.D_le (H := (cc E.χ).ker.map K.toSubgroup.subtype)
        (K.isClosed.isClosedMap_subtype_val _ (isClosed_eq (continuous_cc E.χ) continuous_const))
        (fun i hi => ⟨⟨i, hi.2⟩, E.alg.unr E.fixed (u.mono fun m h => h _ ⟨1, one_mem _, one_smul _ _⟩) _ hi.1, rfl⟩)
        ⟨⟨_, φ2.1⟩, (sub_eq_zero.1 e).symm, rfl⟩ ⟨hg, g.2⟩
      obtain rfl := Subtype.ext e
      simp [Mix.up, cc_eq_one.1 ha]
    exact ⟨_, _, hasLim_const_iff.2 (l.inv₀ n), (u.and (l.eventually_ne n)).mono fun _ h => ⟨fun _ => inv_mul_cancel₀ h.2, absurd h.1⟩⟩
  obtain ⟨_, h1⟩ := exists_hasLim (sum_le E.fixed (γ := γ) (ne.mono fun m h g hg => (γ1 m h hg).2) zero_le_one (E.alg.le_one E.fixed))
  obtain ⟨_, h2⟩ := exists_hasLim ((ne.and (E.alg.le_one E.fixed)).mono fun m h =>
    norm_mul_le_of_le (wittSubring_le_integers (((v m).char ^ Z.resDeg (fixedGrp K) (v m) - 1) * c m).2) (h.2 _ (y1 m h.1).2))
  refine h.const (h1.add (h2.mul hz)) fun ψ Y n l => ?_
  filter_upwards [ne, sq_add E.fixed hV.1 v, sq_add E.fixed hI v, sq_lev E.fixed hV, (sq_spec hI).subset (sq_spec hV.1) (sV I hI nI sub),
    ((sq_spec hV.1).not_mem v).1 nV, l, n.alg.alg, n.alg.near_one E.fixed, n.seq, (sq_spec E.hS.1 v).1 hv.1, sq_lev E.fixed E.hS, φ1, hf]
    with m ne e1 e2 lev s nV l a pro same mS levS φ1 hf
  rw [eV, e1] at l
  have sm (w) (hw : w ∈ primeOf (fixedGrp K) (v m)) (i) (a : i ∈ fixedGrp K) (b : i ∈ w.I) : Y m i = E.X m i :=
    same w (hw.elim fun g h => h.2 ▸ levS.stable g h.1 _ mS) i ⟨w.I_le_D b, a⟩
  have iff : Z.IsChar (fixedGrp K) (sq V m) (Y m) ↔ P m := by
    refine ⟨fun h w hw i a b => (sm w hw i a b).symm.trans (h.unr w (fun k => nV ?_) i a b), fun h => ⟨l.cont, l.one, l.mul, fun w k i a b =>
      (em _).elim (fun hw => (sm w hw i a b).trans (h w hw i a b)) fun hw => l.unr w (not_or_intro k hw) i a b⟩⟩
    obtain ⟨g, hg, rfl⟩ := hw
    simpa using lev.stable _ (inv_mem hg) _ k
  simp only [vl, eV, e1, e2]
  rw [eq m ne _ _ _ _ lev s nV l a (crit t) fun g h => pro g h.2, same _ mS _ (y1 m ne), add_mul]
  refine congrArg₂ _ (congrArg₂ _ (Finsupp.sum_congr fun g hg => by rw [same _ mS g (γ1 m ne hg)]) rfl) ?_
  split_ifs with u
  · obtain ⟨x, x1, x2⟩ := φ1.2
    have mD := ((v m).D.mul_mem_cancel_left (inv_mem (pow_mem x1.mem_D _))).1 ((v m).I_le_D x2)
    rw [E.ht.val_norm a (crit t) lev u s nV φ1, mul_assoc, ← mul_assoc (f m), same _ mS _ ⟨mD, φ1.1⟩, hf.1 (iff.1 u)]; simp
  · rw [hf.2 (iff.not.1 u), mul_zero, zero_mul]

theorem step_fixed (hI : IsPrimeSet K I) (sub : I ⊆ E.T) {v : QPlace} (hv : Place.ofSeq p (fun _ => v) ∈ E.S) (nI : Place.ofSeq p (fun _ => v) ∉ I) :
    E.Good A (vl t K E.T (I ∪ (Place.ofSeq p fun _ => v).prime K)) ↔ E.Good A (vl t K E.T I) := by
  obtain ⟨χ₀, a, e⟩ := E.alg.exists_local E.fixed v
  obtain ⟨c, c0, hc⟩ := E.ht.val_local v a (crit t) (wt_one E.ht)
  have key (ψ Y) (n : E.Near ψ Y) (l : HasLevelEventually K E.T Y) :
      ∀ᶠ m in NatHyperfilter, c * vl t K E.T I m (Y m) = vl t K E.T (I ∪ (Place.ofSeq p fun _ => v).prime K) m (Y m) := by
    filter_upwards [sq_add E.fixed hI fun _ => v, sq_lev E.fixed E.hT, (sq_spec hI).isFinPl (fieldSeq E.fixed) hI,
      (sq_spec hI).subset (sq_spec E.hT.1) sub, (sq_spec E.hS.1 _).1 hv, (sq_spec E.hT.1 _).1 (E.sub hv), ((sq_spec hI).not_mem _).1 nI,
      l, n.alg.alg, n.seq, e] with m e1 lev fin s mS mT nI l a same e
    rw [vl, vl, e1, hc _ _ _ lev fin s ⟨mT, nI⟩ l a fun g hg => (same v mS g hg).trans (e g hg)]
  exact ⟨fun h => h.const (.const c⁻¹) fun ψ Y n l => (key ψ Y n l).mono fun m e => by rw [← e, inv_mul_cancel_left₀ c0],
    fun h => h.const (.const c) key⟩

theorem primeSet_conn (ht : t.Good) (hK : t.Over K) : IsPrimeSet K (above p t.conn) :=
  ⟨stable_conn ht hK, (isLevel_pPlaces K.toSubgroup).finite.subset (Set.image_mono conn_subset)⟩

theorem Good.fe (h : E.Good A (vl t K E.T (above p t.conn))) (b : E.Bd (above p t.conn)) :
    E.Good A fun m x => vl t.bar K E.T (above p t.bar.conn) m (cyc p / x) := by
  have hp := (isLevel_pPlaces K.toSubgroup).1
  have c1 := primeSet_conn E.ht E.hK
  have c2 := primeSet_conn E.ht.bar E.hK
  have s1 := conn_subset (t := t)
  have s2 := conn_subset (t := t.bar)
  have s3 := E.hS.2
  have s4 := E.sub
  have any {J : Set (Place p)} (w) (_ : w ∈ J) := (exists_ofSeq_mem_prime K w).imp fun _ h => And.intro h trivial
  have h := (induct (fun I => E.Bd I ∧ E.Good A (vl t K E.T I)) c1 (E.hT.1.diff E.hS.stable) any ⟨b, h⟩
    fun U v hU s m n _ h => step_deep hU (s.trans (by grind)) m n h.1 h.2).2
  have h := induct (fun I => E.Good A (vl t K E.T I)) (c1.union (E.hT.1.diff E.hS.stable)) (E.hS.1.diff hp.1) any h
    fun U v hU s m n _ h => step_tame hU (s.trans (by grind)) m n h
  have atP {I} (hI : IsPrimeSet K I) (e : I ∪ pPlaces p = E.T) : E.Good A (vl t K E.T E.T) ↔ E.Good A (vl t K E.T I) := by
    have := induct (fun U => E.Good A (vl t K E.T U) ↔ E.Good A (vl t K E.T I)) (Q := fun v => ∃ u, v = fun _ => u) hI hp (fun w hw => by
      obtain ⟨g, rfl⟩ := exists_base B hw
      obtain ⟨u, -, a, ha, e⟩ := (base_mem_above (B := B) (g := g)).2 (Set.mem_univ _)
      exact ⟨_, ⟨a⁻¹, inv_mem (E.fixed a ha), inv_smul_eq_iff.2 e⟩, u, rfl⟩) .rfl (by
      rintro U _ hU s m n ⟨u, rfl⟩
      exact (step_fixed hU (s.trans e.le) (s3 m) n).trans)
    rwa [e] at this
  have hI := E.hT.1.diff c2.1
  have h := (atP hI (by grind)).1 ((atP ((c1.union (E.hT.1.diff E.hS.stable)).union (E.hS.1.diff hp.1)) (by grind)).2 h)
  obtain ⟨c, hc⟩ := (((Zeta.LimitFieldCharacters.ae_le (fieldSeq E.fixed) E.hK).and ((sq_lev E.fixed E.hT).and (((sq_spec hI).isFinPl (fieldSeq E.fixed) hI).and
    ((sq_spec hI).subset (sq_spec E.hT.1) Set.diff_subset)))).mono fun m h =>
      E.ht.val_functional_equation (isOpen_fixed E.fixed) h.1 h.2.1 h.2.2.1 h.2.2.2 (crit t)).choice
  obtain ⟨y, hy⟩ := (hc.mono fun _ h => h.2.2).choice
  obtain ⟨z, hz⟩ := exists_hasLim (a := fun m => (c m)⁻¹) (C := 1) (hc.mono fun _ h => by simp [h.2.1])
  refine (h.gauss (γ := fun m => .single (y m)⁻¹ 1) (hy.mono fun m h g hg => ?_) (by simp)).const hz fun ψ Y n l => ?_
  · exact Finset.mem_singleton.1 (Finsupp.support_single_subset hg) ▸ inv_mem h.1
  have e : IsSetSeq (above p t.bar.conn) fun m => sq E.T m \ sq (E.T \ above p t.bar.conn) m := fun v => by
    simp only [Set.mem_diff, eventually_and, ← sq_spec E.hT.1 v, ← (sq_spec hI).not_mem]
    have := Set.mem_of_subset_of_mem (s2.trans E.hT.2) (a := Place.ofSeq p v)
    clear * - this; tauto
  filter_upwards [hc, hy, l, n.alg.alg, sq_eq e] with m hc hy l a e
  rw [vl, vl, e, hy.2 _ l a, Finsupp.sum_single_index (by simp), OneMemClass.coe_one, one_mul, mul_assoc (c m), mul_left_comm _ (c m),
    inv_mul_cancel_left₀ (norm_pos_iff.1 (one_pos.trans_eq hc.2.1.symm)), ← mul_assoc, ← l.mul _ (inv_mem hy.1) _ hy.1, inv_mul_cancel, l.one, one_mul]

end Ctx
end ArtinSoluble.C.Mix.MixedFunctionalEquation
