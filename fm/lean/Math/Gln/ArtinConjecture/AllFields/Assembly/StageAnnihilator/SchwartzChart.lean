import Gln.ArtinConjecture.AllFields.Assembly.StageAnnihilator.FreeTorusAction
import Gln.ArtinConjecture.AllFields.Assembly.StageAnnihilator.WeylAction
noncomputable section
set_option linter.unusedSectionVars false
open NumberField Topology Function
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
namespace ArtinAllFields.Top.StageAnnihilator
open InductionDescent₂
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {S : Finset (Pl K)} {A : ∀ v : Pl K, Subgroup (Fv K v)ˣ} {Λ : Type} [CommRing Λ]
variable {J : Type} [Fintype J] {S₀ : Finset (Pl K)} {A₀ U : ∀ v : Pl K, Subgroup (Fv K v)ˣ} {χ χ₀ : Chars K N Λ} {w : J ↪ Pl K}

variable (N S A) in
def lev (v : Pl K) : Set (GL (Fin N) (Fv K v)) := if v ∈ S then borel₂ (Fin N) (A v) else Loc.maxCompact (Fin N) (Fv K v)

theorem one_lev (v) : 1 ∈ lev N S A v := by
  unfold lev; split_ifs
  exacts [mem_borel_of_mem_unipotent Loc.IwahoriSchwartzHecke.unip_one, Subgroup.one_mem _]

variable (S A χ) in
def Graph (h : GLa K N) (a : Λ) : Prop :=
  (∀ v, localComponentGL v h ∈ lev N S A v) ∧ ∏ v ∈ S, ∏ i, χ v i (invFun Units.val ((localComponentGL v h).val i i)) = a

theorem graph_iff {h a} : Graph S A χ h a ↔ ∃ t, (χ.on S A).IsBorelAt h t ∧ psi S χ t = a := by
  have e {t} (H : (χ.on S A).IsBorelAt h t) : ∏ v ∈ S, ∏ i, χ v i (invFun Units.val ((localComponentGL v h).val i i)) = psi S χ t :=
    Finset.prod_congr rfl fun v m => Finset.prod_congr rfl fun i _ => by rw [(H.diag v m i).1, leftInverse_invFun Units.val_injective]
  constructor
  · rintro ⟨p, rfl⟩
    have q (v) (m : v ∈ S) : localComponentGL v h ∈ borel₂ (Fin N) (A v) := by simpa only [lev, if_pos m] using p v
    choose! t ht using fun v m => (q v m).2
    have H : (χ.on S A).IsBorelAt h t := ⟨fun v (m : v ∉ S) => by simpa [lev, m] using p v, fun v m => (q v m).1, ht⟩
    exact ⟨t, H, (e H).symm⟩
  · rintro ⟨t, H, rfl⟩
    refine ⟨fun v => ?_, e H⟩
    unfold lev; split_ifs with m
    exacts [⟨H.tri v m, _, H.diag v m⟩, H.off v m]

theorem mem_iff_isInd {f} : f ∈ (χ.on S A).ind Λ ↔ IsInd (Graph S A χ) f := by
  simp only [IsInd, graph_iff, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, exists_exists_and_eq_and]; rfl

theorem graph_one : Graph S A χ 1 1 := graph_iff.2 ⟨1, isBorelAt_one_one, map_one _⟩

variable (S A S₀ A₀ χ χ₀ w) in
structure Over : Prop where
  sub : S₀ ⊆ S
  new : ∀ v ∈ S, v ∉ S₀ → v ∈ Set.range w ∧ χ v = 1
  old : ∀ v ∈ S₀, v ∉ Set.range w ∧ A v = A₀ v ∧ χ v = χ₀ v

theorem Over.notMem (H : Over S A S₀ A₀ χ χ₀ w) (j) : w j ∉ S₀ := fun m => (H.old _ m).1 ⟨j, rfl⟩
theorem Over.mem_iff (H : Over S A S₀ A₀ χ χ₀ w) {v} (h : v ∉ Set.range w) : v ∈ S ↔ v ∈ S₀ :=
  ⟨fun m => not_not.1 fun n => h (H.new v m n).1, fun m => H.sub m⟩

theorem Over.graph (H : Over S A S₀ A₀ χ χ₀ w) (h a) :
    Graph S A χ h a ↔ (∀ j, (fac N w).cmp h j ∈ lev N S A (w j)) ∧ Graph S₀ A₀ χ₀ ((fac N w).off h) a := by
  have e {v} (m : v ∉ Set.range w) : localComponentGL v ((fac N w).off h) ∈ lev N S₀ A₀ v ↔ localComponentGL v h ∈ lev N S A v := by
    simp only [fac_off_ne w m, lev, H.mem_iff m]
    split_ifs with n
    · rw [(H.old v n).2.1]
    · rfl
  simp only [Graph, fac_cmp, ← and_assoc]
  refine and_congr ⟨fun p => ⟨fun _ => p _, fun v => ?_⟩, fun p v => ?_⟩ (Eq.congr_left ?_)
  · obtain ⟨j, rfl⟩ | m := em (v ∈ Set.range w)
    · rw [fac_off]; exact one_lev _
    · exact (e m).2 (p v)
  · obtain ⟨j, rfl⟩ | m := em (v ∈ Set.range w)
    exacts [p.1 j, (e m).1 (p.2 v)]
  · rw [← Finset.prod_subset H.sub fun v m n => by simp [(H.new v m n).2]]
    exact Finset.prod_congr rfl fun v m => by rw [fac_off_ne w (H.old v m).1, (H.old v m).2.2]

theorem Over.tens₀ (H : Over S A S₀ A₀ χ χ₀ w) :
    IsTens (fac N w) (fun j => sph Λ (Fin N) (Fv K (w j))) ((fac N w).other (Graph S₀ A₀ χ₀)) ((χ₀.on S₀ A₀).ind Λ).subtype := by
  have : Over S₀ A₀ S₀ A₀ χ₀ χ₀ w := ⟨subset_rfl, fun _ m n => (n m).elim, fun v m => ⟨(H.old v m).1, rfl, rfl⟩⟩
  have := this.graph
  simp only [lev, H.notMem, if_false] at this
  exact (IsTens.of_ind (fun j => isModel_sph (Loc.isTame_units_adic (w j))) (Submodule.injective_subtype _) graph_one this
    fun f => Iff.trans (by simp) mem_iff_isInd).1

variable (S A S₀ A₀ χ χ₀ w) in
structure Deep : Prop extends Over S A S₀ A₀ χ χ₀ w where
  mem : ∀ j, w j ∈ S
  deep : ∀ j, Loc.IsDeep Λ (A (w j))

theorem Deep.triv (H : Deep S A S₀ A₀ χ χ₀ w) (j) : χ (w j) = 1 := (H.new _ (H.mem j) (H.notMem j)).2

variable (N S A U) in
abbrev DiamondGroup₄ : Type := ∀ a : S × Fin N, (U a.1).map (QuotientGroup.mk' (A a.1))
variable (N S A U) in
def incl : DiamondGroup₄ N S A U →* TorusQuotient₂ N S A := .mk' (fun x a => (x a).1) fun _ _ => rfl
theorem incl_injective : Injective (incl N S A U) := fun _ _ h => funext fun a => Subtype.ext (congrFun h a)

theorem exists_incl (x : DiamondGroup₄ N S A U) : ∃ t : Tor K N, (∀ v ∈ S, ∀ i, t v i ∈ U v) ∧ tq S A t = incl N S A U x := by
  have h (v) (m : v ∈ S) (i) : ∃ u ∈ U v, (QuotientGroup.mk u : _ ⧸ A v) = (x (⟨v, m⟩, i)).1 := (x (⟨v, m⟩, i)).2
  choose! t p q using h
  exact ⟨t, p, funext fun a => q a.1 a.1.2 a.2⟩

variable (A) in
def frob (ϖ : ∀ v : Pl K, (Fv K v)ˣ) (a : S × Fin N) : TorusQuotient₂ N S A := fun b => if b = a then QuotientGroup.mk (ϖ b.1) else 1

def permute (σ : Pl K → Equiv.Perm (Fin N)) : TorusQuotient₂ N S A →* TorusQuotient₂ N S A := .mk' (fun x a => x (a.1, (σ a.1).symm a.2)) fun _ _ => rfl

theorem permute_frob (σ ϖ) (a : S × Fin N) : permute σ (frob A ϖ a) = frob A ϖ (a.1, σ a.1 a.2) := funext fun b =>
  if_congr (by simp +contextual [Prod.ext_iff, Equiv.symm_apply_eq]) rfl rfl

namespace SchwartzModule₂
variable {B V : Type} [CommRing B] [Algebra Λ B] [AddCommGroup V] [Module Λ V] [Module B V] [IsScalarTower Λ B V] (X : SchwartzModule₂ S A χ B V)
  (H : Deep S A S₀ A₀ χ χ₀ w)

def eta (ϖ : ∀ v : Pl K, (Fv K v)ˣ) (e : ∀ v, (U v).map (QuotientGroup.mk' (A v)) →* Polynomial Λ) : DiamondGroup₄ N S A U →* B where
  toFun x := ∏ a, Polynomial.aeval (X.τ (frob A ϖ a)) (e a.1 (x a))
  map_one' := by simp
  map_mul' _ _ := by simp [Finset.prod_mul_distrib]

include H in
theorem tens : IsTens (fac N w) (fun j => Loc.integ Λ (A (w j))) ((fac N w).other (Graph S₀ A₀ χ₀)) X.ι ∧
    ∀ v, Good (fac N w) (fun j => borel₂ (Fin N) (A (w j))) ((fac N w).other (Graph S₀ A₀ χ₀)) (X.ι v) := by
  have := H.graph
  simp only [lev, H.mem, if_true] at this
  exact IsTens.of_ind (fun j => isModel_integ (H.deep j)) X.inj graph_one this fun f => X.range.trans mem_iff_isInd

def weyl : Representation Λ (J → Equiv.Perm (Fin N)) V := (X.tens H).1.act H.deep

theorem weyl_ρ (σ γ v) : X.weyl H σ (X.ρ γ v) = X.ρ γ (X.weyl H σ v) :=
  (X.tens H).1.act_left H.deep σ (T := (X.ρ γ).restrictScalars Λ) _ (X.ρ_apply γ) v

theorem cmp_away {v} (m : v ∉ Set.range w) (x) : (fac N w).cmp (localToAdelicGL v x) = 1 :=
  funext fun j => (fac_cmp w _ j).trans (cmp_loc_ne (fun e => m ⟨j, e⟩) x)

theorem hecke_X_smul_eq_zero_of_mem {x : Pl K × Fin N} (m : x.1 ∈ S) (v : V) : X.hk (.X x) • v = 0 := X.inj (by rw [hecke_X_smul_eq_ite, if_pos m, map_zero])
theorem hecke_X_smul_eq_sum_of_notMem {x : Pl K × Fin N} (m : x.1 ∉ S) (v g) :
    X.ι (X.hk (.X x) • v) g = ∑ a ∈ cosets x.1 x.2, X.ι v (g * localToAdelicGL x.1 a.out) := by rw [hecke_X_smul_eq_ite, if_neg m, hecke_eq_sum]

theorem weyl_hecke_smul (σ T v) : X.weyl H σ (X.hk T • v) = X.hk T • X.weyl H σ v := by
  induction T using MvPolynomial.induction_on generalizing v with
  | C c => simp only [MvPolynomial.algHom_C, algebraMap_smul, LinearMap.map_smul]
  | add p q hp hq => simp only [map_add, add_smul, hp, hq]
  | mul_X p x hp =>
    rw [map_mul, mul_smul, mul_smul, hp]
    refine congrArg _ ?_
    by_cases m : x.1 ∈ S
    · simp only [X.hecke_X_smul_eq_zero_of_mem m, map_zero]
    · exact (X.tens H).1.map_away (X.tens H).1 _ (T := X.hk (.X x) • .id) (T' := X.hk (.X x) • .id) (cosets x.1 x.2) (fun a => localToAdelicGL x.1 a.out)
        (fun _ => cmp_away (fun ⟨j, e⟩ => m (e ▸ H.mem j)) _) (X.hecke_X_smul_eq_sum_of_notMem m) (X.hecke_X_smul_eq_sum_of_notMem m) v

theorem weyl_τ (σ x v) : X.weyl H σ (X.τ x • v) = X.τ (permute (extend w σ 1) x) • X.weyl H σ v := by
  obtain ⟨t, rfl⟩ := torusQuotient_surjective x
  obtain ⟨s, e, at', off⟩ : ∃ s : Tor K N, permute (extend w σ 1) (tq S A t) = tq S A s ∧ (∀ j, s (w j) ∘ σ j = t (w j)) ∧
      ∀ v ∉ Set.range w, s v = t v := ⟨fun v i => t v ((extend w σ 1 v).symm i), rfl,
    fun j => funext fun i => by simp [w.injective.extend_apply], fun v m => by simp only [extend_apply' _ _ _ m]; rfl⟩
  have ap (t v g) : X.ι (X.τ (tq S A t) • v) g = psi S χ t⁻¹ * X.ι v (g * (torusDiagonalEmbedding S t)⁻¹) := by
    simpa only [map_inv, inv_inv] using X.τ_apply (borel_dia t⁻¹) v g
  have c : psi S χ s⁻¹ = psi S χ t⁻¹ := Finset.prod_congr rfl fun u _ => by
    obtain ⟨j, rfl⟩ | m := em (u ∈ Set.range w)
    · simp only [H.triv, Pi.one_apply, MonoidHom.one_apply]
    · simp only [Pi.inv_apply, off u m]
  rw [e]
  refine (X.tens H).1.act_tor H.deep σ (fun j => s (w j)) (x := torusDiagonalEmbedding S t) (x' := torusDiagonalEmbedding S s) (fun j => by rw [fac_cmp, cmpGL_dia_of_mem (H.mem j), at'])
    (fun j => by rw [fac_cmp, cmpGL_dia_of_mem (H.mem j)]) (gl_ext fun u => ?_) (psi S χ t⁻¹) (T := X.τ (tq S A t) • .id) (T' := X.τ (tq S A s) • .id)
    (ap t) (by rw [← c]; exact ap s) v
  obtain ⟨j, rfl⟩ | m := em (u ∈ Set.range w)
  · rw [fac_off, fac_off]
  · rw [fac_off_ne w m, fac_off_ne w m]
    by_cases n : u ∈ S
    · rw [cmpGL_dia_of_mem n, cmpGL_dia_of_mem n, off u m]
    · rw [cmpGL_dia_of_notMem n, cmpGL_dia_of_notMem n]

omit [Fintype J] in
theorem exists_extend {β : Pl K → Type} (w : J ↪ Pl K) (f : ∀ j, β (w j)) (g : ∀ v, β v) :
    ∃ h : ∀ v, β v, (∀ j, h (w j) = f j) ∧ ∀ v ∉ Set.range w, h v = g v := by
  have this (v) : ∃ x : β v, (∀ j, w j = v → x ≍ f j) ∧ (v ∉ Set.range w → x = g v) := by
    obtain ⟨j, rfl⟩ | m := em (v ∈ Set.range w)
    exacts [⟨f j, fun i e => by rw [w.injective e], by simp⟩, ⟨g v, fun j e => (m ⟨j, e⟩).elim, fun _ => rfl⟩]
  choose h a b using this
  exact ⟨h, fun j => eq_of_heq (a _ j rfl), b⟩

variable (w) in
def Iwahori (v : V) : Prop := ∀ t : ∀ j, Fin N → (Fv K (w j))ˣ, (∀ j i, t j i ∈ Loc.units (Fv K (w j))) →
  ∀ g, X.ι v (g * (fac N w).loc fun j => Loc.diag (t j)) = X.ι v g

include H
theorem τ_deep (t : Tor K N) (h : ∀ u ∈ S₀, t u = 1) (v g) :
    X.ι (X.τ (tq S A t)⁻¹ • v) g = X.ι v (g * (fac N w).loc fun j => Loc.diag (t (w j))) := by
  have a : psi S χ t = 1 := Finset.prod_eq_one fun u m => by
    by_cases n : u ∈ S₀
    · simp [h u n]
    · simp [(H.new u m n).2]
  have b : torusDiagonalEmbedding S t = (fac N w).loc fun j => Loc.diag (t (w j)) := gl_ext fun u => by
    obtain ⟨j, rfl⟩ | m := em (u ∈ Set.range w)
    · rw [fac_loc, cmpGL_dia_of_mem (H.mem j)]
    · rw [fac_loc_ne w m]
      by_cases n : u ∈ S
      · rw [cmpGL_dia_of_mem n, h u ((H.mem_iff m).1 n), map_one]
      · rw [cmpGL_dia_of_notMem n]
  rw [X.τ_apply (borel_dia t), a, b, one_mul]

theorem fixed_iff (hU : ∀ v, U v = if v ∈ S₀ then ⊥ else Loc.units (Fv K v)) (v : V) : (∀ x, X.τ (incl N S A U x) • v = v) ↔ X.Iwahori w v := by
  refine ⟨fun h t ht g => ?_, fun h x => ?_⟩
  · obtain ⟨s, at', off⟩ := exists_extend (β := fun v => Fin N → (Fv K v)ˣ) w t 1
    have m (u i) : s u i ∈ U u := by
      obtain ⟨j, rfl⟩ | m := em (u ∈ Set.range w)
      · rw [at', hU, if_neg (H.notMem j)]; exact ht j i
      · rw [off u m]; exact one_mem _
    obtain rfl := funext at'
    refine (X.τ_deep H s (fun u n => off u (H.old u n).1) v g).symm.trans ?_
    obtain ⟨x, hx⟩ : ∃ x, tq S A s = incl N S A U x := ⟨fun a => ⟨_, _, m a.1 a.2, rfl⟩, rfl⟩
    rw [hx, ← map_inv (incl N S A U), h]
  · obtain ⟨t, m, e⟩ := exists_incl x⁻¹
    refine X.inj (funext fun g => ?_)
    have := X.τ_deep H t (fun u n => funext fun i => by simpa [hU, n] using m u (H.sub n) i) v g
    rw [e, map_inv (incl N S A U), inv_inv] at this
    exact this.trans (h _ (fun j i => by simpa [hU, H.notMem j] using m _ (H.mem j) i) g)

end SchwartzModule₂
end ArtinAllFields.Top.StageAnnihilator
