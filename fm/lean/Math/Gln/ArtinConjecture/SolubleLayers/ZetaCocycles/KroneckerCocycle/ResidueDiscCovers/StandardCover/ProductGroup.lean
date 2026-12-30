import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.StandardCover.LocalSchwartzFunctions
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Main
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LubinTate.Dwork
noncomputable section
open Matrix NumberField Filter Topology Function
namespace ArtinSoluble.Z.K.ResidueDiscCover.StandardCover
open C.Rec (Disc M Emb Pole)
open scoped C.Rec.Symb
set_option linter.unusedSectionVars false
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {n J : Type} [Fintype n] [Fintype J]

variable (ι) in
theorem exists_ringHom_eq_padicEmb (σ : k →+* ℂ) : ∃ f : Af k →+* ℂ_[p], padicEmb ι σ = f ∧ ∀ x, f (algebraMap k _ x) = ι (σ x) := by
  obtain ⟨w, h, -⟩ := existsUnique_induces ι σ
  obtain ⟨e, -, a, -, b⟩ := padicEmb_spec h
  exact ⟨e.comp (Ad.ev w), funext b, a⟩

open Classical in
theorem padicEmb_idem_of_induces {σ} {w : Pl k} (h : Induces ι σ w) (P) : padicEmb ι σ (idem P) = if w ∈ P then 1 else 0 := by
  obtain ⟨e, -, -, -, b⟩ := padicEmb_spec h
  exact (b _).trans ((congrArg e Ad.ev_idem).trans (by simp))

namespace ProductGroupLogarithms
instance (F : Fld k ι) : Inhabited (Emb p F.K) := ⟨(IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]).comp F.K.val⟩
theorem ind (F : Fld k ι) (τ) : Induces ι (F.σ τ) F.w := (F.induces _).2 ⟨τ, rfl⟩

open Classical in
theorem j_idem (F : Fld k ι) (P) : F.j (idem P) = if F.w ∈ P then 1 else 0 :=
  (default : Emb p F.K).injective ((F.eq _ _).trans ((padicEmb_idem_of_induces (ind F _) P).trans (by simp)))

theorem j_cont (F : Fld k ι) : Continuous F.j :=
  (AddMonoidHomClass.isometry_of_norm (default : Emb p F.K) fun _ => C.Rec.norm_emb ..).comp_continuous_iff.1
    ((Ad.continuous_padicEmb ι _).congr fun _ => (F.eq _ _).symm)

theorem p_lt (F : Fld k ι) : ‖(p : F.K)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] F.K), norm_algebraMap']; exact Padic.norm_p_lt_one

theorem shrink (l : Leg k ι) (N : ℕ) : ∀ᶠ a in 𝓝 (0 : l.K), ∀ x, l.G.D.rad (a • x) ≤ l.G.D.rad x ^ 2 ^ N := by
  induction N with
  | zero => simpa only [pow_zero, pow_one] using l.small
  | succ N ih =>
    obtain ⟨m, h⟩ := l.G.contract _ (p_lt l.toFld)
    filter_upwards [((continuous_const_mul ((p : l.K) ^ m)⁻¹).tendsto' 0 0 (mul_zero _)).eventually ih] with a ha x
    have := (h _).trans (pow_le_pow_left₀ (norm_nonneg _) (ha x) 2)
    rwa [smul_smul, mul_inv_cancel_left₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)), ← pow_mul] at this

theorem mor_const {α β X Y : Type} [Fintype α] [Fintype β] (D : Disc p α X) (E : Disc p β Y) (y : Y) : D.IsMor E ⊤ fun _ => y :=
  fun _ _ => C.Rec.Disc.const_mem trivial
end ProductGroupLogarithms

variable (k ι J) in
structure Legs where
  l : J → Leg k ι
  inj : Injective fun j => (l j).w
  witt : ∀ j, C.Rec.CompletedUnramifiedIntegers p (l j).K ≤ Witt p
  ε : Fin (Module.finrank ℚ k / 2) ≃ Σ j, Fin (l j).d

namespace Legs
open ProductGroupLogarithms C.Rec.Disc
variable (𝔏 : Legs k ι J) {z : P.Roots p}

def G : Type := ∀ j, (𝔏.l j).G.X
instance : AddCommGroup 𝔏.G := Pi.addCommGroup
instance : Module (Af k) 𝔏.G := @Pi.module J _ _ _ _ fun j => Module.compHom (𝔏.l j).G.X (𝔏.l j).j
def D : Disc p (Fin (Module.finrank ℚ k / 2)) 𝔏.G := piDisc (fun j => (𝔏.l j).G.D) 𝔏.ε
def pr (j : J) : 𝔏.G →+ (𝔏.l j).G.X := Pi.evalAddMonoidHom _ j
@[simp] theorem factorProj_smul (j) (a : Af k) (x) : 𝔏.pr j (a • x) = (𝔏.l j).j a • 𝔏.pr j x := rfl
theorem ext_factorProj {x y} (h : ∀ j, 𝔏.pr j x = 𝔏.pr j y) : x = y := funext h

theorem coord_factorProj (j x i) : (𝔏.l j).G.D.T (𝔏.pr j x) i = 𝔏.D.T x (𝔏.ε.symm ⟨j, i⟩) :=
  congrArg (fun s : Σ j, Fin (𝔏.l j).d => (𝔏.l s.1).G.D.T (𝔏.pr s.1 x) s.2) (𝔏.ε.apply_symm_apply ⟨j, i⟩).symm
theorem isMor_factorProj (j) (R) : 𝔏.D.IsMor (𝔏.l j).G.D R (𝔏.pr j) := fun i a => by simpa only [coord_factorProj] using T_mem _ a
theorem mor_of {α X : Type} [Fintype α] {E : Disc p α X} {R} {φ : X → 𝔏.G} (h : ∀ j, E.IsMor (𝔏.l j).G.D R fun x => 𝔏.pr j (φ x)) : E.IsMor 𝔏.D R φ :=
  fun i => h (𝔏.ε i).1 (𝔏.ε i).2

theorem rad_smul {α : Type} {F : Filter α} {a : α → Af k} (h : ∀ j, Tendsto (fun s => (𝔏.l j).j (a s)) F (𝓝 0)) (N : ℕ) :
    ∀ᶠ s in F, ∀ x, 𝔏.D.rad (a s • x) ≤ 𝔏.D.rad x ^ 2 ^ N := by
  filter_upwards [eventually_all.2 fun j => (h j).eventually (shrink _ N)] with s h x
  refine (pi_norm_le_iff_of_nonneg (pow_nonneg (norm_nonneg _) _)).2 (𝔏.ε.symm.surjective.forall.2 fun ⟨j, i⟩ => ?_)
  rw [← coord_factorProj, factorProj_smul]
  refine (C.Rec.Ser.norm_T_le _ _).trans ((h j _).trans (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_) _))
  rw [coord_factorProj]; exact C.Rec.Ser.norm_T_le _ _

abbrev grp : Grp k p where
  G := 𝔏.G
  D := 𝔏.D
  rad_zero := norm_eq_zero.2 (funext fun i => congrFun (norm_eq_zero.1 (𝔏.l (𝔏.ε i).1).G.rad_zero) (𝔏.ε i).2)
  add_mor := 𝔏.mor_of fun j => ((𝔏.l j).G.add_mor.mono (𝔏.witt j)).comp (((𝔏.isMor_factorProj j _).comp isMor_fst).prod ((𝔏.isMor_factorProj j _).comp isMor_snd))
  smul_mor a := 𝔏.mor_of fun j => (((𝔏.l j).G.smul_mor ((𝔏.l j).j a)).mono (𝔏.witt j)).comp (𝔏.isMor_factorProj j _)
  contract := by
    simpa only [Nat.cast_smul_eq_nsmul, pow_one] using (𝔏.rad_smul (F := atTop) (a := fun N : ℕ => (p ^ N : ℕ)) (fun j => by
      simpa only [map_natCast, map_pow, Nat.cast_pow] using tendsto_pow_atTop_nhds_zero_of_norm_lt_one (p_lt (𝔏.l j).toFld)) 1).exists
  small ρ hρ ε hε := by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hρ
    exact (𝔏.rad_smul (a := id) (fun j => (j_cont (𝔏.l j).toFld).tendsto' 0 0 (map_zero _)) N).mono fun a h x hx => (h x).trans
      ((pow_le_pow_of_le_one (norm_nonneg _) (rad_lt _ _).le N.lt_two_pow_self.le).trans ((pow_le_pow_left₀ (norm_nonneg _) hx N).trans hN.le))

def σ (s : Σ j, Emb p (𝔏.l j).K) : k →+* ℂ := (𝔏.l s.1).σ s.2
def Q : Set (Pl k) := Set.range fun j => (𝔏.l j).w
theorem lists : Lists (fun j => (𝔏.l j).toFld) 𝔏.Q := ⟨𝔏.inj, rfl⟩
@[simp] theorem mem_Q (j) : (𝔏.l j).w ∈ 𝔏.Q := ⟨j, rfl⟩

theorem σ_inj : Injective 𝔏.σ := by
  rintro ⟨j, τ⟩ ⟨j', τ'⟩ (e : (𝔏.l j).σ τ = (𝔏.l j').σ τ')
  obtain rfl : j = j' := 𝔏.inj ((existsUnique_induces ι _).unique (ind _ τ) (e ▸ ind _ τ'))
  rw [show τ = τ' from AlgHom.ext ((𝔏.l j).onto.forall.2 fun x => by rw [Fld.eq, Fld.eq, e])]

theorem off_iff (s) : (∀ w ∈ 𝔏.Q, ¬ Induces ι s w) ↔ ¬ ∃ a, 𝔏.σ a = s := by simp [Q, Fld.induces, σ]

theorem padicEmb_idem_eq_zero {s} (h : ¬ ∃ a, 𝔏.σ a = s) : padicEmb ι s (idem 𝔏.Q) = 0 := by
  obtain ⟨w, i, -⟩ := existsUnique_induces ι s
  rw [padicEmb_idem_of_induces i, if_neg fun m => (𝔏.off_iff s).2 h w m i]

theorem supp (x : 𝔏.G) : idem 𝔏.Q • x = x := 𝔏.ext_factorProj fun j => by simp [j_idem]

theorem cases_σ (s) : (∃ j τ, (𝔏.l j).σ τ = s) ∨ ¬ ∃ a, 𝔏.σ a = s := (em _).imp_left Sigma.exists.1

variable (t : ∀ j, (𝔏.l j).LocalFactorType z)

def q : (k →+* ℂ) → 𝔏.G →+ ℂ_[p] :=
  extend 𝔏.σ (fun s => .mk' (fun x => ((𝔏.l s.1).G.per z (t s.1).v s.2)⁻¹ * (𝔏.l s.1).G.q s.2 (𝔏.pr s.1 x)) fun _ _ => by rw [map_add, C.Rec.Cover.q_add, mul_add]) 0
theorem q_on (j τ x) : 𝔏.q t ((𝔏.l j).σ τ) x = ((𝔏.l j).G.per z (t j).v τ)⁻¹ * (𝔏.l j).G.q τ (𝔏.pr j x) :=
  DFunLike.congr_fun (𝔏.σ_inj.extend_apply _ _ ⟨j, τ⟩) x
theorem q_off {s} (h : ¬ ∃ a, 𝔏.σ a = s) : 𝔏.q t s = 0 := extend_apply' _ _ _ h

theorem q_mem (s) : ⇑(𝔏.q t s) ∈ 𝔏.D.hol := by
  obtain ⟨j, τ, rfl⟩ | h := 𝔏.cases_σ s
  · rw [funext (𝔏.q_on t j τ)]; exact mul_mem (const_mem trivial) ((𝔏.isMor_factorProj j _).comp_mem (mem_hol ((𝔏.l j).G.q_mem τ)))
  · rw [𝔏.q_off t h]; exact zero_mem _

theorem q_smul (s) (a : Af k) (x) : 𝔏.q t s (a • x) = padicEmb ι s a * 𝔏.q t s x := by
  obtain ⟨j, τ, rfl⟩ | h := 𝔏.cases_σ s
  · rw [q_on, q_on, factorProj_smul, C.Rec.Cover.q_smul, Fld.eq, mul_left_comm]
  · simp [𝔏.q_off t h]

theorem q_v {Φ} (fit : ∀ j, (t j).Fits Φ) {v} (hv : ∀ j, 𝔏.pr j v = (t j).v) (s) : 𝔏.q t s v = if s ∈ Φ then 0 else padicEmb ι s (idem 𝔏.Q) := by
  obtain ⟨j, τ, rfl⟩ | h := 𝔏.cases_σ s
  · rw [q_on, hv, padicEmb_idem_of_induces (ind _ τ), if_pos (𝔏.mem_Q j)]
    split_ifs with h <;> rw [fit j] at h
    · obtain ⟨i, rfl⟩ := h
      exact mul_eq_zero_of_right _ (by simpa using (t j).base.zeros.zero i 1)
    · simp [C.Rec.Cover.per, (t j).base.ne τ h]
  · simp [𝔏.q_off t h, 𝔏.padicEmb_idem_eq_zero h]

theorem rank (s) (f : 𝔏.G →+ ℂ_[p]) (hf : ⇑f ∈ 𝔏.D.hol) (e : ∀ a x, f (algebraMap k (Af k) a • x) = ι ((s : k →+* ℂ) a) * f x) : ∃ c, ∀ x, f x = c * 𝔏.q t s x := by
  classical
  replace e (x) : ∀ a : Af k, f (a • x) = padicEmb ι s a * f x := by
    have c : Continuous (f.comp ((smulAddHom (Af k) 𝔏.G).flip x)) := continuous_of_tendsto_nhds_zero _ <|
      f.map_zero ▸ (C.Rec.Leg.Dwork₂.tendsto_origin 𝔏.grp.rad_zero hf).comp (tendsto_comap_iff.2 (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε =>
        (𝔏.grp.small _ (𝔏.D.rad_lt x) ε hε).mono fun a h => mem_closedBall_zero_iff.2 ((norm_norm _).trans_le (h x le_rfl))))
    obtain ⟨g, g1, g2⟩ := exists_ringHom_eq_padicEmb ι s
    exact fun a => denseRange_algebraMap.induction_on a (isClosed_eq c ((Ad.continuous_padicEmb ι s).mul continuous_const)) fun a => by rw [e, g1, g2]
  obtain ⟨j, τ, rfl⟩ | h := 𝔏.cases_σ s
  swap; · exact ⟨0, fun x => by simpa [supp, 𝔏.padicEmb_idem_eq_zero h] using e x (idem 𝔏.Q)⟩
  obtain ⟨i, i1, i0⟩ : ∃ i : (𝔏.l j).G.X →+ 𝔏.G, (∀ x, 𝔏.pr j (i x) = x) ∧ ∀ j' ≠ j, ∀ x, 𝔏.pr j' (i x) = 0 :=
    ⟨.single (fun j => (𝔏.l j).G.X) j, Pi.single_eq_same (M := fun j => (𝔏.l j).G.X) j, fun _ => Pi.single_eq_of_ne (M := fun j => (𝔏.l j).G.X)⟩
  have m : (𝔏.l j).G.D.IsMor 𝔏.D ⊤ i := 𝔏.mor_of fun j' => by
    obtain rfl | n := eq_or_ne j' j
    · simp only [i1]; exact isMor_id
    · simp only [i0 _ n]; exact mor_const _ _ _
  obtain ⟨c, h⟩ := (𝔏.l j).rank τ (f.comp i) (m.comp_mem hf) <| (𝔏.l j).onto.forall.2 fun a x => by
    rw [Fld.eq]
    exact (congrArg f (𝔏.ext_factorProj fun j' => by obtain rfl | n := eq_or_ne j' j <;> simp [*])).trans (e (i x) a)
  refine ⟨c * (𝔏.l j).G.per z (t j).v τ, fun x => ?_⟩
  have := e x (idem {(𝔏.l j).w})
  rw [padicEmb_idem_of_induces (ind _ τ), if_pos (Set.mem_singleton _), one_mul] at this
  rw [q_on, mul_assoc, mul_inv_cancel_left₀ ((t j).per_ne τ), ← h, ← this]
  refine congrArg f (𝔏.ext_factorProj fun j' => ?_)
  obtain rfl | n := eq_or_ne j' j
  · simp [j_idem, i1]
  · simp [j_idem, i0 _ n, 𝔏.inj.ne n]

end Legs

end ArtinSoluble.Z.K.ResidueDiscCover.StandardCover
