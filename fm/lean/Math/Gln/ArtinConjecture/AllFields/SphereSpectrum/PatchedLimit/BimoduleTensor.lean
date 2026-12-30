import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.Defs
noncomputable section
namespace ArtinAllFields.SphereSpectrum.Lim
open CategoryTheory ArtinSoluble Ch TensorProduct DirectSum
open ArtinAllFields.SphereSpectrum.Pat (DGModule LinearComplexDiagram)
variable {R A V : Type} [CommRing R] [CommRing A] [AddCommGroup V] [Module A V] {ρ : R →+* Module.End A V} {Y : OperatorCalculus.Cx R}
namespace Prod

variable (R A) in
def tmulHom [Module R V] [SMulCommClass R A V] (M : Type) [AddCommGroup M] [Module R M] : M →+ V →ₗ[A] V ⊗[R] M :=
  .mk' (fun y => ⟨⟨(· ⊗ₜ y), fun _ _ => add_tmul ..⟩, fun _ _ => rfl⟩) fun _ _ => LinearMap.ext fun _ => tmul_add ..

variable (ρ) in
theorem exists_piece (M : Type) [AddCommGroup M] [Module R M] : ∃ (P : ModuleCat.{0} A) (b : M →+ V →ₗ[A] P),
    (∀ (r : R) y v, b (r • y) v = b y (ρ r v)) ∧ (∀ Q : P → Prop, (∀ y v, Q (b y v)) → (∀ x y, Q x → Q y → Q (x + y)) → ∀ x, Q x) ∧
    ∀ (T : Type) [AddCommGroup T] [Module A T] (f : M →+ V →ₗ[A] T), (∀ (r : R) y v, f (r • y) v = f y (ρ r v)) →
      ∃ g : P →ₗ[A] T, ∀ y v, g (b y v) = f y v := by
  let _ := Module.compHom V ρ
  have : SMulCommClass R A V := ⟨fun r => (ρ r).map_smul⟩
  have ind (Q : V ⊗[R] M → Prop) (h : ∀ y v, Q (v ⊗ₜ y)) (add : ∀ x y, Q x → Q y → Q (x + y)) (x : V ⊗[R] M) : Q x :=
    x.induction_on (by simpa using h 0 0) (fun _ _ => h _ _) add
  refine ⟨.of A (V ⊗[R] M), tmulHom R A M, fun r y v => (smul_tmul r v y).symm, ind, fun T _ _ f h => ?_⟩
  let g : V ⊗[R] M →+ T := liftAddHom (LinearMap.toAddMonoidHom'.comp f).flip fun r v y => (h r y v).symm
  exact ⟨⟨g.toAddHom, fun a => ind (fun x => g (a • x) = a • g x) (fun y => (f y).map_smul a) (by simp +contextual)⟩, fun _ _ => rfl⟩

variable (ρ) in
theorem exists_graded (h : ∀ n > 0, Subsingleton (Y.X n)) : ∃ (X : DGModule A) (b : _), IsTens ρ Y X b ∧
    ∀ n (Q : X → Prop), (∀ y v, Q (b n y v)) → (∀ x y, Q x → Q y → Q (x + y)) → ∀ x ∈ DifferentialGrading.X (-n), Q x := by
  choose P b bal ind lift using fun n : ℤ => exists_piece ρ (Y.X (-n))
  have ex (n : ℤ) : ∃ c : Y.X n →+ V →ₗ[A] ⨁ n, P n, ∀ m (e : -m = n) y v, c (e ▸ y) v = lof A ℤ (fun n => P n) m (b m y v) := by
    obtain ⟨n, rfl⟩ := neg_surjective n
    refine ⟨.mk' (fun y => lof A ℤ (fun n => P n) n ∘ₗ b n y) (by simp [LinearMap.comp_add]), fun m e => ?_⟩
    obtain rfl := neg_injective e
    exact fun _ _ => rfl
  choose c hc using ex
  replace hc : ∀ m y v, c (-m) y v = lof A ℤ (fun n => P n) m (b m y v) := fun m => hc _ m rfl
  replace bal : ∀ n (r : R) y v, c n (r • y) v = c n y (ρ r v) := neg_surjective.forall.2 (by simp [hc, bal])
  replace lift (T : Type) [AddCommGroup T] [Module A T] (f : ∀ n, Y.X n →+ V →ₗ[A] T) (h : ∀ n (r : R) y v, f n (r • y) v = f n y (ρ r v)) :
      ∃ g : (⨁ n, P n) →ₗ[A] T, ∀ n y v, g (c n y v) = f n y v := by
    choose g hg using fun n => lift n T (f _) (h _)
    exact ⟨toModule A ℤ T g, neg_surjective.forall.2 (by simp [hc, hg])⟩
  obtain ⟨D, hD⟩ := lift _ (fun n => (c (n + 1)).comp (Y.d n (n + 1)).hom.toAddMonoidHom) (by simp [bal])
  change ∀ n y v, _ = c (n + 1) ((Y.d n (n + 1)).hom y) v at hD
  let _ : DifferentialGrading (⨁ n, P n) := ⟨D.toAddMonoidHom, fun n => (DirectSum.of (fun n => P n) n).range⟩
  have deg : ∀ n y v, c n y v ∈ DifferentialGrading.X (-n) := neg_surjective.forall.2 fun n y v => by rw [neg_neg, hc]; exact ⟨_, rfl⟩
  replace ind (n : ℤ) (Q : (⨁ n, P n) → Prop) (h : ∀ y v, Q (c (-n) y v)) (add : ∀ x y, Q x → Q y → Q (x + y)) : ∀ x ∈ DifferentialGrading.X n, Q x := by
    rintro _ ⟨x, rfl⟩
    exact ind n (fun x => Q (lof A ℤ (fun n => P n) n x)) (by simpa [hc] using h) (by simp +contextual [add]) x
  have all {Q : (⨁ n, P n) → Prop} (h : ∀ n y v, Q (c n y v)) (add : ∀ x y, Q x → Q y → Q (x + y)) (x : ⨁ n, P n) : Q x :=
    x.induction_on (by simpa using h 0 0 0) (fun n x => ind n Q (h _) add _ ⟨x, rfl⟩) add
  refine ⟨.of (M := ⨁ n, P n) ⟨D.map_smul, ?_, all (Q := fun x => D (D x) = 0) (fun n y v => ?_) (by simp +contextual),
    fun {n x} => ind n (D · ∈ DifferentialGrading.X (n - 1)) (fun y v => ?_) (by simp +contextual [add_mem]) x, Pat.pat.internal_range,
    fun n hn => (AddSubgroup.eq_bot_iff_forall _).2 (ind n _ (fun y v => ?_) (by simp +contextual))⟩, c, ⟨bal, deg, hD, all, lift⟩,
    fun n Q h => ind _ Q (by rwa [neg_neg])⟩
  · rintro a n _ ⟨x, rfl⟩; exact ⟨a • x, (lof A ℤ (fun n => P n) n).map_smul a x⟩
  · rw [hD, hD, show (Y.d (n + 1) _).hom ((Y.d n _).hom y) = 0 from congr(($(Y.d_comp_d n (n + 1) (n + 1 + 1))).hom y)]; simp
  · rw [hD, show n - 1 = -(-n + 1) by ring]; apply deg
  · simp [(h (-n) (by omega)).elim y 0]

end Prod

variable (ρ Y) in
theorem exists_isTens (h : ∀ n > 0, Subsingleton (Y.X n)) : ∃ (X : DGModule A) (b : _), IsTens ρ Y X b :=
  let ⟨X, b, t, _⟩ := Prod.exists_graded ρ h; ⟨X, b, t⟩

theorem exists_bimodule_tensor_diagram {J : Type} [SmallCategory J] {V : J → Type} [∀ c, AddCommGroup (V c)] [∀ c, Module A (V c)]
    (ρ : ∀ c, R →+* Module.End A (V c)) (f : ∀ {c c'}, (c ⟶ c') → V c →ₗ[A] V c') (id : ∀ c v, f (𝟙 c) v = v)
    (comp : ∀ {c c' c''} (u : c ⟶ c') (u' : c' ⟶ c'') v, f (u ≫ u') v = f u' (f u v))
    (nat : ∀ {c c'} (u : c ⟶ c') r v, f u (ρ c r v) = ρ c' r (f u v)) (Y : OperatorCalculus.Cx R) (h : ∀ n > 0, Subsingleton (Y.X n)) :
    ∃ (X : LinearComplexDiagram A J) (b : ∀ c n, Y.X n →+ V c →ₗ[A] X.obj c), (∀ c, IsTens (ρ c) Y (X.obj c) (b c)) ∧
      ∀ {c c'} (u : c ⟶ c') n y v, X.map u (b c n y v) = b c' n y (f u v) := by
  choose X b t ind using fun c => Prod.exists_graded (ρ c) h
  have ex (c c' : J) (u : c ⟶ c') : ∃ g : X c →ₗ[A] X c', ∀ n y v, g (b c n y v) = b c' n y (f u v) :=
    (t c).lift _ (fun n => (LinearMap.lcomp A _ (f u)).toAddMonoidHom.comp (b c' n)) (by simp [(t c').bal, nat])
  choose g hg using ex
  refine ⟨⟨X, g _ _, fun {c c'} u => ⟨neg_surjective.forall.2 fun n => ind c n _ ?_ ?_, (t c).ind ?_ ?_⟩, fun c => (t c).ind ?_ ?_,
    fun u u' => (t _).ind ?_ ?_⟩, b, t, hg _ _⟩ <;> simp +contextual [hg, id, comp, add_mem, fun c => (t c).deg, fun c => (t c).comm]

theorem IsTens.exists_sum [Module R V] (act : ∀ r v, ρ r v = r • v) {X : DGModule A} {b} (t : IsTens ρ Y X b) :
    ∃ e : (⨁ n, V ⊗[R] Y.X n) ≃+ X, ∀ n y v, e (.of _ n (v ⊗ₜ y)) = b n y v := by
  have : SMulCommClass R A V := ⟨by simp [← act]⟩
  obtain ⟨g, hg⟩ : ∃ g : X →ₗ[A] ⨁ n, V ⊗[R] Y.X n, ∀ n y v, g (b n y v) = .of _ n (v ⊗ₜ y) :=
    t.lift _ (fun n => .mk' (fun y => lof A ℤ (fun n => V ⊗[R] Y.X n) n ∘ₗ Prod.tmulHom R A _ y) (by simp [LinearMap.comp_add]))
      fun n r y v => by rw [act]; exact congrArg (lof A ℤ (fun n => V ⊗[R] Y.X n) n) (smul_tmul r v y).symm
  obtain ⟨f, hf⟩ : ∃ f : (⨁ n, V ⊗[R] Y.X n) →+ X, ∀ n y v, f (.of _ n (v ⊗ₜ y)) = b n y v :=
    ⟨toAddMonoid fun n => liftAddHom (LinearMap.toAddMonoidHom'.comp (b n)).flip fun r v y => act r v ▸ (t.bal n r y v).symm, by simp⟩
  refine ⟨⟨⟨f, g, fun x => x.induction_on ?_ (fun n z => z.inductionOn ?_ ?_) ?_, t.ind ?_ ?_⟩, f.map_add⟩, hf⟩ <;> simp +contextual [hf, hg]

end ArtinAllFields.SphereSpectrum.Lim
