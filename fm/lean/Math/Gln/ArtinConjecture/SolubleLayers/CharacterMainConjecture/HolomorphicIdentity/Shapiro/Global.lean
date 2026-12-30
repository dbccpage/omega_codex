import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.Shapiro.Local
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Continuity
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.DeepPrimes
noncomputable section
namespace ArtinSoluble.C.Mix.HolomorphicIdentity.Shapiro₂
open Lines Matrix
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {K L : LimitField p} {S T : Set (Place p)} {ν : Type} [Fintype ν] [DecidableEq ν]
  {V : MatRep L.toSubgroup ν (Qp p)} {ψ : Z.Twist K} {h : L.toSubgroup → ν → Qp p}

theorem act_coe (g : L.toSubgroup) (u) : act V g u = V g *ᵥ u := by simp [act]

theorem lin_char (g x i) : (MatRep.ofChar ψ.toMonoidHom).lin g x i = ψ g * x () := by simp [MatRep.lin_apply, MatRep.ofChar, mulVec, dotProduct]

theorem cocycle_inK_iff : (Coc L.toSubgroup (act V) fun g => h (inK _ g)) ↔ ∀ a b, h (a * b) = h a + V.lin a (h b) :=
  ⟨fun z a b => by simpa [inK_mul a.2 b.2, act, MatRep.lin_apply] using z a a.2 b b.2, fun z _ a _ b => (congrArg h (inK_mul a b)).trans (z _ _)⟩

open Classical in
theorem exists_ind [Nonempty ν] (le : K ≤ L) (s : ν → L.toSubgroup) (d : ν → (Qp p)ˣ)
    (hV : ∀ g i j, V g i j = if h : ((s i)⁻¹ * g * s j).1 ∈ K then ↑(d i / d j * ψ ⟨_, h⟩) else 0) :
    ∃ π v, ∃ t : ν → 𝔾 p, Ind L.toSubgroup K.toSubgroup (act V) (fun g => ψ (inK _ g)) π v t := by
  obtain ⟨o⟩ := ‹Nonempty ν›
  obtain ⟨f, f1, f0, hV⟩ : ∃ f : 𝔾 p → Qp p, (∀ g ∈ K.toSubgroup, f g = ψ (inK _ g)) ∧ (∀ g ∉ K.toSubgroup, f g = 0) ∧
      ∀ g i j, V g i j = d i / d j * f ((s i).1⁻¹ * g * s j) :=
    ⟨fun g => if h : g ∈ K then ψ ⟨g, h⟩ else 0, fun g m => by rw [inK_of_mem m]; exact dif_pos m, fun g m => dif_neg m, fun g i j => by simp [hV]⟩
  have one : f 1 = 1 := by rw [f1 1 (one_mem _), show inK K.toSubgroup 1 = 1 from inK_coe K.toSubgroup 1, map_one]; rfl
  have mul : ∀ k ∈ K.toSubgroup, ∀ g, f (k * g) = ψ (inK _ k) * f g ∧ f (g * k) = ψ (inK _ k) * f g := fun k a g => by
    by_cases b : g ∈ K.toSubgroup
    · simp [f1 _ (mul_mem a b), f1 _ (mul_mem b a), f1 g b, inK_mul a b, inK_mul b a, mul_comm]
    · simp [f0 g b, f0 _ (mt (mul_mem_cancel_left a).1 b), f0 _ (mt (mul_mem_cancel_right a).1 b)]
  have A : Acts L.toSubgroup (act V) := fun a x b y u => by simp [act, inK_mul x y]
  have id : ∀ u, act V 1 u = u := fun u => (act_coe 1 u).trans (by simp)
  obtain ⟨π, hπ⟩ : ∃ π : (ν → Qp p) →ₗ[Qp p] Qp p, ∀ g ∈ L.toSubgroup, ∀ u, π (act V g u) = ∑ j, f (g * s j) * (u j / d j) := by
    refine ⟨(d o).1⁻¹ • .proj o ∘ₗ (V (s o)).mulVecLin, fun g m u => ?_⟩
    lift g to L.toSubgroup using m
    show _ * (V _ *ᵥ _) o = _
    rw [act_coe, mulVec_mulVec, ← map_mul, mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [hV, Subgroup.coe_mul, inv_mul_cancel_left]; field_simp
  have z : ∀ i j, i ≠ j → f ((s i).1⁻¹ * s j) = 0 := fun i j n => by simpa [n] using hV 1 i j
  have co : ∀ i u, π (act V (s i).1⁻¹ u) = u i / d i := fun i u => by
    rw [hπ _ (inv_mem (s i).2), Fintype.sum_eq_single i fun j n => by rw [z i j n.symm, zero_mul]]; simp [one]
  have ext : ∀ u u', (∀ i, π (act V (s i).1⁻¹ u) = π (act V (s i).1⁻¹ u')) → u = u' := by simp [co, funext_iff]
  obtain ⟨v, hv⟩ : ∃ v, ∀ g ∈ L.toSubgroup, π (act V g v) = f g := ⟨act V (s o).1⁻¹ (Pi.single o (d o)), fun g m => by
    rw [← A g m _ (inv_mem (s o).2), hπ _ (mul_mem m (inv_mem (s o).2)), Fintype.sum_eq_single o fun j n => by simp [n]]; simp⟩
  refine ⟨π, v, _, ⟨le, ?_, A, fun g m u => ?_, fun g m => ext _ _ fun i => ?_, by rw [← id v, hv 1 (one_mem _), one], fun g m n => (hv g m).trans (f0 g n)⟩,
    id, fun i => inv_mem (s i).2, fun i j m => by_contra fun n => Units.ne_zero _ ((f1 _ m).symm.trans (by simpa using z i j n)), ext⟩
  · have := K.toSubgroup.finiteIndex_of_finite_quotient; exact Subgroup.FiniteIndex.index_ne_zero
  · conv_rhs => rw [← id u, hπ 1 (one_mem _)]
    simp [hπ g (le m), mul g m, Finset.mul_sum, mul_assoc]
  · have := inv_mem (s i).2
    rw [← A _ this g (le m), hv _ (mul_mem this (le m)), map_smul, map_smul, hv _ this]; exact (mul g m _).2

variable {π : (ν → Qp p) →ₗ[Qp p] Qp p} {v : ν → Qp p} {t : ν → 𝔾 p}

variable (K π h) in
def sh (g : K.toSubgroup) (_ : Unit) : Qp p := π (h (inK _ g))

variable (I : Ind L.toSubgroup K.toSubgroup (act V) (fun g => ψ (inK _ g)) π v t)
include I

theorem triv_down (D : Subgroup (𝔾 p)) : (∃ x, ∀ g, g.1 ∈ D → h g = V.lin g x - x) →
    ∃ x, ∀ g, g.1 ∈ D → sh K h π g = (MatRep.ofChar ψ.toMonoidHom).lin g x - x := fun ⟨x, e⟩ => ⟨fun _ => π x, fun g m => funext fun _ => by
  rw [sh, e _ (by rwa [inK_of_mem (I.le g.2)]), Pi.sub_apply, lin_char]; simpa [act, MatRep.lin_apply] using I.proj g g.2 x⟩

theorem triv_up (z : Coc L.toSubgroup (act V) fun g => h (inK _ g)) (D : Subgroup (𝔾 p))
    (H : ∀ l ∈ L.toSubgroup, ∃ x, ∀ g : K.toSubgroup, l⁻¹ * g.1 * l ∈ D → sh K h π g = (MatRep.ofChar ψ.toMonoidHom).lin g x - x) :
    ∃ x, ∀ g, g.1 ∈ D → h g = V.lin g x - x := by
  refine (I.triv z D fun l m => (H l m).elim fun x e => ⟨x (), fun g a b => ?_⟩).imp fun x e g m => by simpa [act, MatRep.lin_apply] using e g g.2 m
  rw [inK_of_mem a, ← lin_char _ _ ()]; exact congrFun (e ⟨g, a⟩ b) ()

variable (hS : IsLevel L S) (unr : UnramOutside L K S) (pt : IsPt S ψ)
include hS unr pt

theorem inertia {w l g} (n : w ∉ S) (hl : l ∈ L.toSubgroup) (m : g ∈ w.I ⊓ L.toSubgroup) : l * g * l⁻¹ ∈ K.toSubgroup ∧ ψ (inK _ (l * g * l⁻¹)) = 1 := by
  have n := mt (hS.stable.smul_mem_iff hl).1 n
  have i := (Place.conj_mem_I_smul (g := l)).2 m.1
  have k := unr _ n ⟨i, L.mul_mem (L.mul_mem hl m.2) (L.inv_mem hl)⟩
  exact ⟨k, inK_of_mem k ▸ pt.unr _ n _ i⟩

theorem cocycles_iff (z : Coc L.toSubgroup (act V) fun g => h (inK _ g)) (hT : IsStable L T) (sub : S ⊆ T) :
    h ∈ V.cocycles ℤ_[p] T ↔ sh K h π ∈ (MatRep.ofChar ψ.toMonoidHom).cocycles ℤ_[p] T := by
  have e : sh K h π = fun g _ => π (h (Subgroup.inclusion I.le g)) := funext₂ fun g _ => by rw [sh, inK_of_mem (I.le g.2)]; rfl
  rw [mem_contCocycles, mem_contCocycles]
  refine ⟨fun c => ⟨fun a b => funext fun _ => ?_, ?_, fun g m => ?_⟩, fun c => ⟨cocycle_inK_iff.1 z, ?_, fun g ⟨w, n, m⟩ => I.ext _ _ fun j => ?_⟩⟩
  · rw [Pi.add_apply, lin_char]; simpa [sh, I.proj a a.2] using congrArg π (z a (I.le a.2) b (I.le b.2))
  · rw [e]; exact (c.cont.comp (continuous_inclusion I.le)).map ((LinearMap.pi fun _ : Unit => π).restrictScalars ℤ_[p])
  · ext; simp [e, c.unr (Subgroup.inclusion I.le g) m]
  swap
  · obtain ⟨a, b⟩ := inertia I hS unr pt (mt (@sub w) n) (I.mem j) ⟨m, g.2⟩
    have : π (h (inK _ (t j * g * (t j)⁻¹))) = 0 :=
      congrFun (c.unr ⟨_, a⟩ ⟨_, mt (hT.smul_mem_iff (I.mem j)).1 n, Place.conj_mem_I_smul.2 m⟩) ()
    simpa [b, this] using I.conj z (I.mem j) a
  have : ∀ j, ContinuousAt (fun g => π (act V (t j) (h g))) 1 := fun j => by
    have k : Continuous fun g : L.toSubgroup => t j * g * (t j)⁻¹ := by fun_prop
    have f : Continuous fun g => sh K h π g () + (ψ g * π (h (inK _ (t j))) - π (h (inK _ (t j)))) :=
      (P.continuous_dual c.cont (.proj ())).add (by fun_prop)
    refine ContinuousOn.continuousAt (continuousOn_iff_continuous_restrict.2 ?_) ((K.isOpen.preimage k).mem_nhds (by simp))
    refine (f.comp ((k.comp continuous_subtype_val).subtype_mk fun g => g.2)).congr fun ⟨g, (m : t j * g * (t j)⁻¹ ∈ K.toSubgroup)⟩ => ?_
    have := I.conj z (I.mem j) m
    rw [inK_coe, inK_of_mem m] at this; exact this.symm
  have : ContinuousAt h 1 := by
    simpa only [I.sum, ContinuousAt] using tendsto_finsetSum .univ fun j _ => (this j).tendsto.smul_const (act V (t j)⁻¹ v)
  refine P.isCont_cocycle V.lin (cocycle_inK_iff.1 z) fun φ => φ.continuous_on_pi.comp (continuous_iff_continuousAt.2 fun g => ?_)
  rw [show h = fun x => h g + V.lin g (h (g⁻¹ * x)) from funext fun x => by rw [← cocycle_inK_iff.1 z, mul_inv_cancel_left]]
  exact continuousAt_const.add ((V.lin g).continuous_on_pi.continuousAt.comp (this.comp_of_eq (by fun_prop) (inv_mul_cancel g)))

theorem exists_prime {q : Marked p} {ℓ : ν → Qp p} (deep : q.IsDeep L) (new : q.w ∉ S) (line : IsLineMat 1 (V (inK _ q.φ)) ℓ 0 0) :
    ∃ (q' : Marked p) (e : ℕ) (a : Qp p) (l : 𝔾 p), l ∈ L.toSubgroup ∧ e ≠ 0 ∧ a ≠ 0 ∧ q'.IsDeep K ∧ q'.w = l • q.w ∧
      (q'.τ = l * q.τ * l⁻¹ ∧ q'.φ = l * q.φ ^ e * l⁻¹) ∧ ψ (inK _ q'.φ) = 1 ∧
      (∀ w ∈ q.w.prime L, w ∉ q'.w.prime K → ∃ g : K.toSubgroup, ↑g ∈ w.D ∧ ψ g ≠ 1) ∧
      ∀ h : L.toSubgroup → ν → Qp p, (Coc L.toSubgroup (act V) fun g => h (inK _ g)) →
        ℓ ⬝ᵥ h (inK _ q.τ) = a * e * sh K h π (inK _ q'.τ) () ∧ ℓ ⬝ᵥ h (inK _ q.φ) = a * sh K h π (inK _ q'.φ) () := by
  obtain ⟨u, u1, un⟩ := line.exists_unit
  have bij : Function.Bijective fun y => act V q.φ y - y + (ℓ ⬝ᵥ y) • u := by
    convert show Function.Bijective _ from ⟨mulVec_injective_iff_isUnit.2 un, mulVec_surjective_iff_isUnit.2 un⟩ using 2
    simp [act, add_mulVec, sub_mulVec, vecMulVec_mulVec]
  have inv : ∀ y, ℓ ⬝ᵥ act V q.φ y = ℓ ⬝ᵥ y := by simp [act, dotProduct_mulVec, line.vecMul_φ]
  have φL := deep.isFrob.mem; have τL := deep.isTau.1
  obtain ⟨l, hl, a, a0, H⟩ := I.line φL (dotProductBilin (Qp p) (Qp p) ℓ) inv (u₀ := u) (by simp [u1]) (bij.2.forall.2 fun y => ⟨y, by simp [inv, u1]⟩)
  have d : (l • q).IsDeep L := deep.conj fun x => (mul_mem_cancel_right (inv_mem hl)).trans (mul_mem_cancel_left hl)
  have ur := unr _ (mt (hS.stable.smul_mem_iff hl).1 new)
  have e0 : K.toSubgroup.relIndex ((l • q).w.D ⊓ L) ≠ 0 := mt (Subgroup.relIndex_eq_zero_of_le_right inf_le_right) I.fin
  have fr := d.isFrob.pow (L := K) I.le ur; have pw := d.isFrob.pow_mem_iff (L := K) I.le ur
  generalize K.toSubgroup.relIndex _ = e at e0 fr pw
  simp only [Marked.smul_φ, conj_pow] at fr pw
  obtain ⟨one, fix, val⟩ := H e e0 pw
  have ine := fun l hl => inertia (l := l) I hS unr pt new hl τL
  refine ⟨⟨l • q.w, l * q.τ * l⁻¹, l * q.φ ^ e * l⁻¹⟩, e, a, l, hl, e0, a0, ⟨⟨d.moving, ⟨⟨d.isTau.1.1, (ine l hl).1⟩,
    fun σ m => d.isTau.2 σ ⟨m.1, I.le m.2⟩⟩, fr⟩, d.deep.mono I.le⟩, rfl, ⟨rfl, rfl⟩, Units.ext one, ?_,
    fun h z => ⟨(fix _ ?_).trans ?_, (val _ z).trans ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩ n
    by_contra! k
    obtain ⟨y, y0, f, o⟩ := I.exists_fixed q.w.D hx fun g a b => by rw [inK_of_mem a, k _ (Place.mem_D_smul.2 b)]; rfl
    have f := f _ φL deep.isFrob.mem_D
    have : ℓ ⬝ᵥ y = 0 := (fix y f).trans (mul_eq_zero_of_right _ (o l hl fun g a b => n ⟨_, inv_mem b, by simp [mul_smul, Place.mem_D.1 (inv_mem a)]⟩))
    exact y0 (bij.1 (by simp [f, this]))
  · have : ∀ y, act V q.τ y = y := fun y => I.ext _ _ fun j => by
      simpa [conjHom_apply₃, (ine _ (I.mem j)).2] using (I.summand (.id _) (I.mem j)).proj q.τ (ine _ (I.mem j)).1 y
    have k := z _ φL _ τL.2
    rw [(deep.deep.commute ⟨deep.isFrob.mem_D, φL⟩ ⟨q.w.I_le_D τL.1, τL.2⟩).eq, z _ τL.2 _ φL, this, add_comm] at k
    exact (add_left_cancel k).symm
  · rw [I.conj z hl (ine l hl).1, (ine l hl).2]; simp [sh, inK_of_mem (ine l hl).1]
  · rw [I.conj z hl fr.mem, one]; simp [sh, inK_of_mem fr.mem]

end ArtinSoluble.C.Mix.HolomorphicIdentity.Shapiro₂
