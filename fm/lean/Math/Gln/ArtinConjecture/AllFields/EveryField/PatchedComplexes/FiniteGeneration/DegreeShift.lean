import Gln.ArtinConjecture.AllFields.Chains.PoincareDuality.SuccessiveMinima
import Gln.ArtinConjecture.AllFields.Chains.Orbits
import Gln.ArtinConjecture.AllFields.Chains.Homotopy
noncomputable section
open scoped Classical Pointwise
open Filter Function
namespace ArtinAllFields.EF.Sh.HomologyFiniteGeneration
open ArtinAllFields.Ch ArtinAllFields.Ch.PD
variable {K R A B Y Z : Type} [Field K] [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] {N : ℕ} [MulAction (GeneralLinearOver K N) Y] [MulAction (GeneralLinearOver K N) Z]
  (ρ : Representation R (GeneralLinearOver K N) A) (S : Submodule R A) {n : ℤ}

class BoundaryQuotientChoice where out : Prop
variable [BoundaryQuotientChoice]
def boundary₂ (s : List (SubspaceFlagVertex K N)) : Prop := BoundaryQuotientChoice.out ∧ (tits K N).bd s

def sys : Sys R (GeneralLinearOver K N) (SubspaceFlagVertex K N) A := ⟨(· • ·), (ρ ·), fun _ => S, fun s => if boundary₂ s then ⊤ else ⊥⟩
def Stable : Prop := ∀ γ, ∀ a ∈ S, ρ γ a ∈ S
def HasFiniteHomology₂ {G I : Type} (Φ : Sys R G I A) (n : ℤ) : Prop := ∃ L : Submodule R Φ.Ch, L.FG ∧ ∀ z ∈ DifferentialGrading.X n, d z = 0 → ∃ y, z - d y ∈ L

structure IsInd (P : Y → A →ₗ[R] A) : Prop where
  stable : Stable ρ S
  mem : ∀ y, ∀ a ∈ S, P y a ∈ S
  eqv : ∀ γ y a, P (γ • y) (ρ γ a) = ρ γ (P y a)
  orth : ∀ y z a, P y (P z a) = if z = y then P z a else 0
  sum : ∀ a ∈ S, ∃ T : Finset Y, ∑ y ∈ T, P y a = a
  fg : ∀ y, (S.map (P y)).FG

variable {ρ S} {τ : Representation R (GeneralLinearOver K N) B} {T : Submodule R B}
theorem mem_null {s a} : a ∈ (sys ρ S).null s ↔ boundary₂ s ∨ a = 0 := by by_cases h : boundary₂ s <;> simp [sys, h]

theorem Stable.valid (h : Stable ρ S) : (sys ρ S).Valid where
  act_one := one_smul _
  act_mul := mul_smul
  free _ _ e := mul_eq_right.1 (congrArg Vx.g e)
  lin γ := (ρ γ).isLinear
  ρ_one := by simp [sys]
  ρ_mul := by simp [sys]
  sub_anti _ _ _ _ := le_rfl
  null_anti _ _ _ l _ m := mem_null.2 ((mem_null.1 m).imp_left fun ⟨o, F, a, b, c⟩ => ⟨o, F, a, b, fun v m => c v (l m)⟩)
  sub_act γ _ := h γ
  null_act γ _ _ m := mem_null.2 ((mem_null.1 m).imp (fun ⟨o, F, a, b, c⟩ => ⟨o, (Cut.pre γ).symm F, by simpa using a, by simpa using b,
    Cut.shares_smul'.2 (by simpa using c)⟩) (by rintro rfl; exact (ρ γ).map_zero))

theorem isMap (f : B →ₗ[R] A) (e : ∀ γ b, f (τ γ b) = ρ γ (f b)) (le : ∀ b ∈ T, f b ∈ S) : (sys τ T).IsMap (sys ρ S) id id f :=
  ⟨fun _ _ => rfl, fun _ _ => ⟨by simp, by simp⟩, fun γ _ _ b _ => e γ b, fun _ _ => le, fun _ _ _ _ m => mem_null.2 ((mem_null.1 m).imp (by simp) (by rintro rfl; exact f.map_zero))⟩

theorem lift {G I : Type} {Φ : Sys R G I B} {Ψ : Sys R G I A} {f} (m : Φ.IsMap Ψ id id f) (su : ∀ s, ∀ a ∈ Ψ.sub s, ∃ b ∈ Φ.sub s, f b = a) {z} (h : z ∈ DifferentialGrading.X n) :
    ∃ x ∈ DifferentialGrading.X n, Φ.map Ψ id f x = z :=
  Sys.mem_of_deg (AddMonoidHom.id Ψ.Ch) (S := (DifferentialGrading.X n).map (Φ.map Ψ id f).toAddMonoidHom)
    (fun s a k l => let ⟨b, k, e⟩ := su s a k; ⟨Φ.of s b, Sys.of_mem l, by simp [m.map_of k, e]⟩) h

variable [IsNoetherianRing R]

theorem few_sys_of_quotient (f : B →ₗ[R] A) (e : ∀ γ b, f (τ γ b) = ρ γ (f b)) (su : T.map f = S) (v : Stable ρ S) (v₁ : Stable τ T) (v₂ : Stable τ (T ⊓ f.ker))
    (h₁ : HasFiniteHomology₂ (sys τ T) n) (h₂ : HasFiniteHomology₂ (sys τ (T ⊓ f.ker)) (n - 1)) : HasFiniteHomology₂ (sys ρ S) n := by
  obtain ⟨L₁, f₁, h₁⟩ := h₁
  obtain ⟨L₂, f₂, h₂⟩ := h₂
  have mq := isMap (T := T) (S := S) f e fun b m => su.le ⟨b, m, rfl⟩
  have mi := isMap (ρ := τ) (τ := τ) (T := T ⊓ f.ker) (S := T) .id (fun _ _ => rfl) fun _ => And.left
  have hq := mq.isHom v₁.valid v.valid
  have hi := mi.isHom v₂.valid v₁.valid
  set q := Sys.map (sys τ T) (sys ρ S) id f
  set i := Sys.map (sys τ (T ⊓ f.ker)) (sys τ T) id (LinearMap.id (R := R))
  have inj : i.ker ≤ ⊥ := (mi.ker v₂.valid v₁.valid).trans_le (Submodule.span_le.2 fun _ ⟨s, a, _, z, e⟩ => e ▸ Sys.of_null z)
  have ex : q.ker ≤ i.range := (mq.ker v₁.valid v.valid).trans_le <| Submodule.span_le.2 <| by
    rintro _ ⟨s, a, m, z, rfl⟩
    obtain b | z := mem_null.1 z
    · rw [Sys.of_null (mem_null.2 (.inl b))]; exact zero_mem _
    · exact ⟨Sys.of _ s a, (mi.map_of ⟨m, z⟩).trans (by simp)⟩
  have qi : ∀ x, q (i x) = 0 := LinearMap.congr_fun (f := q ∘ₗ i) (g := 0) <| Sys.hom_ext fun s _ a m =>
    (congrArg q (mi.map_of m)).trans ((mq.map_of m.1).trans (Sys.of_null (mem_null.2 (.inr m.2))))
  have g₁ := v₁.valid.isDifferentialGraded₂
  have g₂ := v₂.valid.isDifferentialGraded₂
  obtain ⟨M, fM, le, sp⟩ : ∃ M : Submodule R _, M.FG ∧ M ≤ g₁.piece n ∧ M.map (Sys.D _) = L₂.map (i ∘ₗ g₂.part (n - 1)) ⊓ (g₁.piece n).map (Sys.D _) := by
    obtain ⟨s, e⟩ := (f₂.map (i ∘ₗ g₂.part (n - 1))).of_le (inf_le_left (b := (g₁.piece n).map (Sys.D _)))
    obtain ⟨t, l, rfl⟩ := Finset.subset_set_image_iff.1 (Submodule.span_le.1 (e.trans_le inf_le_right))
    exact ⟨_, ⟨t, rfl⟩, Submodule.span_le.2 l, by rw [← e, Submodule.map_span, Finset.coe_image]⟩
  refine ⟨_, (f₁.sup fM).map q, fun z m c => ?_⟩
  obtain ⟨x, mx, rfl : q x = z⟩ := lift mq (fun _ _ m => su.ge m) m
  obtain ⟨w, mw, ew⟩ : ∃ w ∈ DifferentialGrading.X (n - 1), i w = d x := by
    obtain ⟨w, e⟩ := ex ((hq.comm x).symm.trans c)
    exact ⟨_, g₂.part_mem _ w, by rw [hi.deg.map_part g₂ g₁, add_zero, e, g₁.part_self (g₁.d_mem mx)]⟩
  obtain ⟨y, hy⟩ := h₂ w mw (inj (show i _ = 0 by rw [← hi.comm, ew, g₁.dd]))
  have mx' : x - i (g₂.part n y) ∈ DifferentialGrading.X n := sub_mem mx (by simpa using hi.deg (g₂.part_mem n y))
  obtain ⟨l, ml, el : d l = d _⟩ := sp.ge (x := d (x - i (g₂.part n y))) ⟨⟨_, hy, by simp [g₂.part_self mw, ew, hi.comm, g₂.d_part]⟩, _, mx', rfl⟩
  obtain ⟨u, hu⟩ := h₁ _ (sub_mem mx' (le ml)) (by rw [map_sub, el, sub_self])
  exact ⟨q u, _, Submodule.add_mem_sup hu ml, by simp only [map_add, map_sub, qi, hq.comm]; abel⟩

variable (Z ρ) in
def perm : Representation R (GeneralLinearOver K N) (Z →₀ A) where
  toFun γ := Finsupp.mapRange.linearMap (ρ γ) ∘ₗ (Finsupp.domLCongr (MulAction.toPerm γ)).toLinearMap
  map_one' := LinearMap.ext fun f => by ext; simp
  map_mul' _ _ := LinearMap.ext fun f => by ext; simp [mul_smul]
@[simp] theorem perm_apply (γ f z) : perm Z ρ γ f z = ρ γ (f (γ⁻¹ • z)) := rfl

variable (R) in
def fibre (π : Z → Y) (y : Y) : (Z →₀ A) →ₗ[R] Z →₀ A := ⟨⟨.filter (π · = y), fun _ _ => Finsupp.filter_add⟩, fun _ _ => Finsupp.filter_smul⟩
@[simp] theorem fibre_apply (π : Z → Y) (y) (f : Z →₀ A) (z) : fibre R π y f z = if π z = y then f z else 0 := rfl

variable {π : Z → Y} (eq : ∀ (γ : GeneralLinearOver K N) z, π (γ • z) = γ • π z) (fin : ∀ y, {z | π z = y}.Finite)
include eq fin

theorem isInd_perm {T} (st : Stable (perm Z ρ) T) (mem : ∀ y, ∀ f ∈ T, fibre R π y f ∈ T) {M : Z → Submodule R A} (fg : ∀ z, (M z).FG) (le : ∀ f ∈ T, ∀ z, f z ∈ M z) :
    IsInd (perm Z ρ) T (fibre R π) := by
  refine ⟨st, mem, fun γ y f => ?_, fun y y' f => ?_, fun f _ => ⟨f.support.image π, ?_⟩, fun y => ?_⟩
  · ext z; simp [eq, inv_smul_eq_iff, apply_ite (ρ γ)]
  · ext z; split_ifs <;> aesop
  · ext z; simp only [Finsupp.finset_sum_apply, fibre_apply, Finset.sum_ite_eq, ite_eq_left_iff]
    exact fun h => (Finsupp.notMem_support_iff.1 (mt (Finset.mem_image_of_mem π) h)).symm
  refine (Submodule.fg_finset_sup (fin y).toFinset (fun z => (M z).map (Finsupp.lsingle z)) fun z _ => (fg z).map _).of_le ?_
  rintro _ ⟨f, m, rfl⟩
  rw [show fibre R π y f = ∑ z ∈ (fin y).toFinset, .single z (f z) by ext; simp [Finsupp.single_apply]]
  exact sum_mem fun z k => Finset.le_sup (f := fun z => (M z).map (Finsupp.lsingle z)) k ⟨_, le f m z, rfl⟩

theorem hasFiniteHomology_of_cover (su : Surjective π) (H : ∀ (A : Type) [AddCommGroup A] [Module R A] (ρ : Representation R (GeneralLinearOver K N) A) S (P : Z → _), IsInd ρ S P → ∀ n : ℕ, HasFiniteHomology₂ (sys ρ S) n)
    {P : Y → _} (h : IsInd ρ S P) (n) : HasFiniteHomology₂ (sys ρ S) n := by
  obtain ⟨k, lt⟩ := exists_nat_gt n
  induction k generalizing A n with
  | zero => exact ⟨⊥, Submodule.fg_bot, fun z m _ => ⟨0, by simpa [h.stable.valid.isDifferentialGraded₂.neg n lt] using m⟩⟩
  | succ k ih => ?_
  obtain lt | rfl : n < k ∨ n = k := by omega
  · exact ih h n lt
  obtain ⟨T, hT⟩ : ∃ T : Submodule R (Z →₀ A), ∀ {f}, f ∈ T ↔ ∀ z, f z ∈ S ∧ P (π z) (f z) = f z :=
    ⟨⨅ z, (S ⊓ LinearMap.eqLocus (P (π z)) .id).comap (Finsupp.lapply z), Submodule.mem_iInf _⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : (Z →₀ A) →ₗ[R] A, ∀ z a, σ (.single z a) = a := ⟨Finsupp.lsum R fun _ => .id, by simp⟩
  have e (γ f) : σ (perm Z ρ γ f) = ρ γ (σ f) := by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add _ _ a b => simp [a, b]
    | single z a => simp [perm, hσ]
  have v₁ : Stable (perm Z ρ) T := fun γ f m => hT.2 fun z => ⟨h.stable _ _ (hT.1 m _).1, by
    rw [perm_apply, ← smul_inv_smul γ (π z), h.eqv, ← eq, (hT.1 m _).2]⟩
  have v₂ : Stable (perm Z ρ) (T ⊓ σ.ker) := fun γ f m => ⟨v₁ γ f m.1, (e γ f).trans (by rw [m.2, map_zero])⟩
  have mem {Y : Type} (π : Z → Y) (y f) (m : f ∈ T) : fibre R π y f ∈ T := hT.2 fun z => by
    rw [show fibre R π y f z = if π z = y then f z else 0 from rfl]; split_ifs; exacts [hT.1 m z, by simp]
  refine few_sys_of_quotient σ e (le_antisymm ?_ fun a m => ?_) h.stable v₁ v₂
    (H _ _ _ _ (isInd_perm (π := id) (fun _ _ => rfl) Set.finite_singleton v₁ (mem _) (fun z => h.fg (π z)) fun f m z => ⟨_, hT.1 m z⟩) k)
    (ih (isInd_perm eq fin v₂ (fun y f m => ⟨mem _ y f m.1, ?_⟩) (fun z => h.fg (π z)) fun f m z => ⟨_, hT.1 m.1 z⟩) _ (by omega))
  · rintro _ ⟨f, m, rfl⟩
    rw [← f.sum_single, map_finsuppSum]; exact sum_mem fun z _ => by simpa only [hσ] using (hT.1 m z).1
  · obtain ⟨U, e⟩ := h.sum a m
    refine e ▸ sum_mem (su.forall.2 fun z _ => ⟨_, hT.2 fun w => ?_, hσ z _⟩)
    by_cases e : z = w <;> simp [Finsupp.single_apply, e, h.orth, h.mem _ a m]
  · refine Eq.trans ?_ ((congrArg (P y) m.2).trans (map_zero _))
    rw [← f.sum_single]; simp only [map_finsuppSum, hσ]
    refine Finsupp.sum_congr fun z _ => ?_
    rw [← (hT.1 m.1 z).2, h.orth]
    by_cases e : π z = y <;> simp [fibre, e, hσ]

end ArtinAllFields.EF.Sh.HomologyFiniteGeneration
