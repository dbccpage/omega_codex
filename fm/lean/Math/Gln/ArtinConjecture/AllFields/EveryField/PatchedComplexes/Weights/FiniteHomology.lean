import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChainsInduction
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.WeightEigenvalues
open CategoryTheory Function Filter Ch _root_.ArtinAllFields.Cx
variable {R R' M M' : Type} [CommRing R] [CommRing R'] [AddCommGroup M] [Module R M] [DifferentialGrading M] [AddCommGroup M'] [Module R' M'] [DifferentialGrading M'] (h : IsDifferentialGraded R M) {n : ℤ} {b : ℕ}

variable (M n b) in
def HomologyCardLt : Prop := ∀ z : Fin b → M, (∀ i, z i ∈ DifferentialGrading.X n) → (∀ i, d (z i) = 0) → ∃ i j, i < j ∧ ∃ y, z j - z i = d y

theorem homologyCardLt_of_finite (i) [Finite (h.cx.homology i)] : ∃ b, HomologyCardLt M (-i) b := by
  let C := h.cx.sc' (i - 1) i (i + 1)
  let Q := LinearMap.ker C.g.hom ⧸ LinearMap.range C.moduleCatToCycles
  have : Finite Q := .of_equiv _ (h.cx.homologyIsoSc' (i - 1) i (i + 1) (by simp) (by simp) ≪≫ C.moduleCatHomologyIso).toLinearEquiv.toEquiv
  refine ⟨Nat.card Q + 1, fun z m c => ?_⟩
  let f (j) : Q := Submodule.Quotient.mk ⟨⟨z j, m j⟩, h.val_injective ((h.val_d rfl _).trans (c j))⟩
  obtain ⟨a, b, l, e⟩ : ∃ a b, a < b ∧ f a = f b := by
    by_contra! n
    simpa using Nat.card_le_card_of_injective f (.of_lt_imp_ne n)
  obtain ⟨y, e⟩ := (Submodule.Quotient.eq _).1 e.symm
  exact ⟨a, b, l, _, (congrArg (fun x => h.val i x.1) e).symm.trans (h.val_d (sub_add_cancel i 1) y)⟩

include h in
theorem HomologyCardLt.kills (f : HomologyCardLt M n b) (u : Rˣ) (z : M) (m : z ∈ DifferentialGrading.X n) (c : d z = 0) : ∃ y, d y = ((u : R) ^ b.factorial - 1) • z := by
  obtain ⟨i, j, l, y, e⟩ := f (fun i => (u : R) ^ i.1 • z) (fun _ => h.smul_mem _ m) (by simp [h.d_smul, c])
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt l)
  obtain ⟨s, hs⟩ := Nat.dvd_factorial (m := k) (n := b) (by omega) (by omega)
  obtain ⟨r, hr⟩ : (u : R) ^ j.1 - u ^ i.1 ∣ u ^ b.factorial - 1 := by
    rw [hk, pow_add, ← mul_sub_one, (u.isUnit.pow _).mul_left_dvd, hs]; exact pow_one_sub_dvd_pow_mul_sub_one ..
  exact ⟨r • y, by rw [h.d_smul, ← e, hr]; module⟩

def NullAt (c : R) (n : ℤ) : Prop := ∃ a b : M →ₗ[R] M, ∀ x, c • h.part n x = d (a x) + b (d x)

theorem part_of {n m} {x : M} (hx : x ∈ DifferentialGrading.X m) : h.part n x = if m = n then x else 0 := h.part_apply n hx

theorem d_part (n) (x : M) : d (h.part (n + 1) x) = h.part n (d x) := by
  refine ExactFreeChains.val_ind h (P := fun x => d (h.part (n + 1) x) = h.part n (d x)) (fun i x => ?_) (by simp +contextual) x
  rw [part_of h (h.val_mem x), part_of h (h.d_mem (h.val_mem x))]
  split_ifs <;> first | omega | simp

variable {h} {c c' : R}

theorem NullAt.succ [Module.Projective R M] (z : NullAt h c n) (k : ∀ z : M, z ∈ DifferentialGrading.X (n + 1) → d z = 0 → ∃ y, d y = c' • z) : NullAt h (c' * c) (n + 1) := by
  obtain ⟨a, b, e⟩ := z
  have dl (x) : h.dLin x = d x := rfl
  let g := h.part (n + 1) ∘ₗ (c • .id - a ∘ₗ h.dLin)
  obtain ⟨a', q⟩ := Module.projective_lifting_property h.dLin.rangeRestrict ((c' • g).codRestrict _ fun x => k (g x) (h.part_mem _ _) (by
    have := congrArg (h.part n) (e (d x))
    simpa [g, dl, h.d_smul, d_part, h.dd, h.part_self (h.part_mem _ _), sub_eq_zero] using this)) h.dLin.surjective_rangeRestrict
  refine ⟨a', c' • h.part (n + 1) ∘ₗ a, fun x => ?_⟩
  rw [show d (a' x) = c' • g x from congr(($q x).1)]
  simp [g, dl, smul_sub, mul_smul]

variable (h) in
theorem exists_nullAt [Module.Projective R M] (f : ∀ n, ∃ b, HomologyCardLt M n b) (n) : ∃ l : List ℕ, ∀ u : Rˣ, NullAt h (l.map fun b => (u : R) ^ b.factorial - 1).prod n := by
  have base (n) (l : n < 0) (c) : NullAt h c n := ⟨0, 0, fun x => by simp [show h.part n x = 0 from (h.neg n l).le (h.part_mem n x)]⟩
  obtain l | l := lt_or_ge n (-1)
  · exact ⟨[], fun _ => base n (by omega) _⟩
  induction n, l using Int.le_induction with
  | base => exact ⟨[], fun _ => base _ (by omega) _⟩
  | succ n _ ih =>
    obtain ⟨⟨l, z⟩, b, f⟩ := And.intro ih (f (n + 1))
    exact ⟨b :: l, fun u => (z u).succ (f.kills h u)⟩

theorem NullAt.baseChange [Algebra R R'] (z : NullAt h c n) (k : IsDifferentialGraded R' M') (E : TensorProduct R R' M ≃ₗ[R'] M') {w : M →ₛₗ[algebraMap R R'] M'}
    (hw : IsHom 0 w) (e : ∀ x, E (1 ⊗ₜ x) = w x) : NullAt k (algebraMap R R' c) n := by
  obtain ⟨a, b, z⟩ := z
  obtain ⟨up, hu⟩ : ∃ up : (M →ₗ[R] M) → M' →ₗ[R'] M', ∀ a x, up a (w x) = w (a x) := ⟨fun a => E.conj (a.baseChange R'), by simp [← e]⟩
  have p : ∀ x, k.part n (w x) = w (h.part n x) := ExactFreeChains.val_ind h (fun i x => by
    rw [part_of h (h.val_mem x), part_of k (hw.deg (h.val_mem x)), add_zero]; split_ifs <;> simp) (by simp +contextual)
  refine ⟨up a, up b, E.surjective.forall.2 fun x => ?_⟩
  induction x with
  | zero => simp
  | add x y a b => simp only [map_add, smul_add, a, b]; abel
  | tmul r x =>
    rw [TensorProduct.tmul_eq_smul_one_tmul]
    simp only [map_smul, k.d_smul, e, hu, hw.comm, p]
    rw [smul_comm, ← w.map_smulₛₗ, z, map_add, smul_add]

theorem NullAt.cx {i} (z : NullAt h c (-i)) : ∃ a b, c • 𝟙 (h.cx.X i) = a ≫ h.cx.d (i - 1) i + h.cx.d i (i + 1) ≫ b := by
  obtain ⟨a, b, z⟩ := z
  obtain ⟨pr, e⟩ : ∃ pr : ∀ i, M →ₗ[R] h.cx.X i, ∀ i x, h.val i (pr i x) = h.part (-i) x := ⟨fun i => (h.part (-i)).codRestrict (h.term i) (h.part_mem _), fun _ _ => rfl⟩
  refine ⟨ModuleCat.ofHom (pr _ ∘ₗ a ∘ₗ h.val _), ModuleCat.ofHom (pr _ ∘ₗ b ∘ₗ h.val _), ModuleCat.hom_ext (LinearMap.ext fun x => h.val_injective ?_)⟩
  change h.val i (c • x) = h.val i ((h.cx.d (i - 1) i).hom (pr _ (a (h.val i x))) + pr i (b (h.val _ ((h.cx.d i (i + 1)).hom x))))
  rw [map_add, h.val_d rfl, h.val_d (by omega), e, e, show -(i - 1) = -i + 1 by ring, d_part, ← map_add, ← z]
  simp only [map_smul, h.part_self (h.val_mem x)]

variable {p N : ℕ} [Fact p.Prime] {K W W' ι G : Type} [Group G] [Field K] [NumberField K] [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R' W'] {X : Side p K} {A : Set (Pos K)}

structure Almost (𝓕 : Filter ι) (𝒮 : Submodule R (G → W)) (𝒯 : Submodule R' (G → W')) (l : ι → (G → W) → G → W') : Prop where
  mem : ∀ n, ∀ f ∈ 𝒮, l n f ∈ 𝒯
  add : ∀ f ∈ 𝒮, ∀ g ∈ 𝒮, ∀ᶠ n in 𝓕, l n (f + g) = l n f + l n g
  eqv : ∀ f ∈ 𝒮, ∀ x, ∀ᶠ n in 𝓕, l n (fun a => f (x⁻¹ * a)) = fun a => l n f (x⁻¹ * a)

variable {𝓕 : Filter ι} {𝒮 : Submodule R (GA K N → W)} {𝒯 : Submodule R' (GA K N → W')} {l : ι → (GA K N → W) → GA K N → W'}
  (al : Almost 𝓕 𝒮 𝒯 l) (hA : A = ∅ ∨ A = .univ) (v : (X.sys 𝒮 A).Valid) (v' : (X.sys 𝒯 A).Valid)
include al hA v v'

theorem Almost.exists_germ : ∃ F : (X.sys 𝒮 A).Ch →+ Germ 𝓕 (X.sys 𝒯 A).Ch, ∀ s, ∀ f ∈ 𝒮, F (Sys.of _ s f) = Germ.ofFun fun n => (X.sys 𝒯 A).of s (l n f) := by
  refine (ExactFreeChains.exists_addHom v (fun s f => if f ∈ 𝒮 then Germ.ofFun (l := 𝓕) fun n => (X.sys 𝒯 A).of s (l n f) else 0) (fun _ => ?_)
    (fun s f (m : f ∈ 𝒮) g (m' : g ∈ 𝒮) => ?_) (fun s f z => ?_) fun γ s f (m : f ∈ 𝒮) => ?_).imp fun F e s f m => (e s f m).trans (if_pos m)
  · exact ite_eq_right_iff.2 fun _ => Germ.coe_eq.2 (.of_forall (by simp))
  · rw [if_pos m, if_pos m', if_pos (add_mem m m')]
    exact Germ.coe_eq.2 ((al.add f m g m').mono fun n e => (congrArg _ e).trans (((X.sys 𝒯 A).isCo_of.lin s).add _ (al.mem n f m) _ (al.mem n g m')))
  · refine ite_eq_right_iff.2 fun m => Germ.coe_eq.2 ((al.add f m f m).mono fun n e => Sys.of_null (mem_vanish.2 fun a ha => ?_))
    obtain rfl : f = 0 := funext fun b => z b (ExactFreeChains.mem_alive_of_mem_alive X hA ha b)
    simpa using congrFun e a
  · rw [if_pos m, if_pos (show (X.sys 𝒮 A).ρ γ f ∈ 𝒮 from v.sub_act γ s f m)]
    exact Germ.coe_eq.2 ((al.eqv f m (X.emb γ)).mono fun n e => (congrArg _ e).trans (v'.of_act γ (al.mem n f m)))

theorem Almost.exists_map : ∃ L : (X.sys 𝒮 A).Ch → ι → (X.sys 𝒯 A).Ch, (∀ x y, ∀ᶠ n in 𝓕, L (x + y) n = L x n + L y n) ∧
    (∀ s, ∀ f ∈ 𝒮, ∀ᶠ n in 𝓕, L (Sys.of _ s f) n = Sys.of _ s (l n f)) ∧ (∀ x, ∀ᶠ n in 𝓕, L (d x) n = d (L x n)) ∧
    ∀ m x, ∀ᶠ n in 𝓕, L (v.isDifferentialGraded₂.part m x) n = v'.isDifferentialGraded₂.part m (L x n) := by
  obtain ⟨F, e⟩ := al.exists_germ hA v v'
  choose L hL using fun x => show ∃ f, Germ.ofFun f = F x from Quotient.exists_rep _
  have add (x y) : ∀ᶠ n in 𝓕, L (x + y) n = L x n + L y n := (Germ.coe_eq (g := L x + L y)).1 (by rw [Germ.coe_add, hL, hL, hL, map_add])
  have of (s f) (m : f ∈ 𝒮) : ∀ᶠ n in 𝓕, L (Sys.of _ s f) n = Sys.of _ s (l n f) := Germ.coe_eq.1 ((hL _).trans (e s f m))
  have ind (a : (X.sys 𝒮 A).Ch →+ (X.sys 𝒮 A).Ch) (b : (X.sys 𝒯 A).Ch →+ (X.sys 𝒯 A).Ch)
      (k : ∀ s, ∀ f ∈ 𝒮, F (a (Sys.of _ s f)) = Germ.ofFun fun n => b (Sys.of _ s (l n f))) (x) : ∀ᶠ n in 𝓕, L (a x) n = b (L x n) := by
    induction x using Sys.Ch.ind with
    | add x y p q => filter_upwards [p, q, add x y, add (a x) (a y)] with n p q r s using by simp only [map_add, p, q, r, s]
    | of s f m => filter_upwards [of s f m, Germ.coe_eq.1 ((hL _).trans (k s f m))] with n p q using by rw [p, q]
  refine ⟨L, add, of, ind d d fun s f m => ?_, fun k => ind (v.isDifferentialGraded₂.part k).toAddMonoidHom (v'.isDifferentialGraded₂.part k).toAddMonoidHom fun s f m => ?_⟩
  · simp only [v.d_of (s := s) m, fun n => v'.d_of (s := s) (al.mem n f m), ArtinSoluble.Z.K.map_cob, e _ f m]
    exact (ArtinSoluble.Z.K.map_cob (Germ.coeAddHom (M := (X.sys 𝒯 A).Ch) 𝓕) _ _).symm.trans (congrArg Germ.ofFun (funext fun n => ArtinSoluble.Z.K.map_cob (Pi.evalAddMonoidHom (fun _ : ι => (X.sys 𝒯 A).Ch) n) _ _))
  · simp only [LinearMap.toAddMonoidHom_coe, part_of v.isDifferentialGraded₂ (Sys.of_mem (s := s) (a := f) (n := s.length - 1) (by simp)),
      fun f => part_of v'.isDifferentialGraded₂ (n := k) (Sys.of_mem (s := s) (a := f) (n := s.length - 1) (by simp))]
    split_ifs
    exacts [e s f m, F.map_zero]

theorem Almost.homologyCardLt_of_retract [𝓕.NeBot] {π} (k : Almost (⊤ : Filter ι) 𝒯 𝒮 π) (ret : ∀ f ∈ 𝒮, ∀ᶠ n in 𝓕, π n (l n f) = f) (few : HomologyCardLt (X.sys 𝒯 A).Ch n b) : HomologyCardLt (X.sys 𝒮 A).Ch n b := by
  obtain ⟨L, add, of, ld, lp⟩ := al.exists_map hA v v'
  obtain ⟨P, add', of', pd, -⟩ := k.exists_map hA v' v
  simp only [eventually_top] at add' of' pd
  have r (x) : ∀ᶠ n in 𝓕, P (L x n) n = x := by
    induction x using Sys.Ch.ind with
    | add x y p q => filter_upwards [p, q, add x y] with n p q r using by rw [r, add', p, q]
    | of s f m => filter_upwards [of s f m, ret f m] with n p q using by rw [p, of' _ _ (al.mem n f m), q]
  intro z m c
  obtain ⟨t, o, e⟩ := ((add 0 0).and (eventually_all.2 fun i => (r (z i)).and ((ld (z i)).and (lp n (z i))))).exists
  obtain ⟨i, j, lt, y, q⟩ := few (fun i => L (z i) t) (fun i => by rw [← v.isDifferentialGraded₂.part_self (m i), (e i).2.2]; exact v'.isDifferentialGraded₂.part_mem _ _)
    fun i => by rw [← (e i).2.1, c]; simpa using o
  exact ⟨i, j, lt, P y t, by rw [sub_eq_iff_eq_add, ← pd, ← (e i).1, ← add', ← q, sub_add_cancel, (e j).1]⟩
end ArtinAllFields.EF.Sh.WeightEigenvalues
