import Gln.ArtinConjecture.AllFields.EveryField.Operators.Duality.FaceMap
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.RowPresentation
namespace ArtinAllFields.EF.Rat.CompressionRigidity
open Ch Function
variable {R M Y Z L : Type} [CommRing R] [AddCommGroup M] [Module R M] [DifferentialGrading M] [AddCommGroup Y] [Module R Y] [DifferentialGrading Y] [AddCommGroup Z] [Module R Z] [DifferentialGrading Z]
  [AddCommGroup L] [Module R L] [DifferentialGrading L] {g : ℤ}

theorem exists_factor (m : IsDifferentialGraded R M) (y : IsDifferentialGraded R Y) {j : M →ₗ[R] Y} (hj : IsHom 0 j) (inj : Injective j) {u : L →ₗ[R] Y} (hu : IsHom g u) (h : ∀ x, ∃ z, j z = u x) :
    ∃ F : L →ₗ[R] M, IsHom g F ∧ ∀ x, j (F x) = u x := by
  choose F e using h
  exact ⟨⟨⟨F, fun _ _ => inj (by simp [e])⟩, fun _ _ => inj (by simp [e])⟩,
    ⟨fun _ x k => Sh.PatchedKunneth.Row.mem_of_inj m y j hj.deg inj (by simpa [e] using hu.deg k), fun x => inj (by simp [← hj.comm, e, hu.comm])⟩, e⟩

theorem exists_pull (m : IsDifferentialGraded R M) (y : IsDifferentialGraded R Y) (l : IsDifferentialGraded R L) {j : M →ₗ[R] Y} {ρ : Y →ₗ[R] Z} (ex : IsHom 0 j ∧ Injective j ∧ Exact j ρ) (hρ : IsHom 0 ρ)
    (sp : ∃ σ : Z →ₗ[R] Y, Deg 0 σ ∧ ∀ x, ρ (σ x) = x) {u : L →ₗ[R] Y} (hu : IsHom g u) (z : Htpy R g (ρ ∘ u) 0) :
    ∃ F : L →ₗ[R] M, IsHom g F ∧ Htpy R g u (j ∘ F) := by
  obtain ⟨σ, dσ, sp⟩ := sp
  obtain ⟨h, dh, z⟩ := z
  obtain ⟨w, e⟩ : ∃ w : L →ₗ[R] Y, ∀ x, w x = u x - (d (σ (h x)) + σ (h (d x))) :=
    ⟨⟨⟨fun x => u x - (d (σ (h x)) + σ (h (d x))), fun _ _ => by simp only [map_add]; abel⟩, fun _ _ => by simp [y.d_smul, l.d_smul, smul_sub]⟩, fun _ => rfl⟩
  refine (exists_factor (g := g) m y ex.1 ex.2.1 (u := w) ⟨fun n x k => ?_, by simp [e, hu.comm, y.dd, l.dd]⟩ fun x => (ex.2.2 _).1 ?_).imp fun F k =>
    ⟨k.1, σ ∘ₗ h, by simpa using dσ.comp dh, by simp [k.2, e]⟩
  · rw [e]; exact sub_mem (hu.deg k) (add_mem (by convert y.d_mem (dσ (dh k)) using 2; omega) (by convert dσ (dh (l.d_mem k)) using 2; omega))
  · simp [e, ← hρ.comm, sp, ← z]

theorem transfer (m : IsDifferentialGraded R M) (z : IsDifferentialGraded R Z) {s : M →ₗ[R] Z} (hs : IsHom 0 s) (bij : Bijective s) {t : Z →ₗ[R] Y} (ht : Ch.IsEquiv R g t) {c : M →ₗ[R] Y}
    (hc : IsHom g c) {r : R} (H : Htpy R g (t ∘ₗ s) fun x => r • c x) {q : Y →ₗ[R] L} (hq : IsHom 0 q) {a : Z →ₗ[R] L} (e : a ∘ₗ s = q ∘ₗ c)
    {F : Z →ₗ[R] Z} {G : L →ₗ[R] L} (hF : IsHom 0 F) (hG : IsHom 0 G) (k : Htpy R g (fun x => q (t (F x))) fun x => G (q (t x))) : Htpy R g (a ∘ F) (G ∘ a) := by
  obtain ⟨i, hi, si⟩ := exists_factor (g := 0) m z hs bij.1 (u := .id) ⟨fun _ _ => by simp, fun _ => rfl⟩ bij.2
  obtain ⟨v, hv, inv, -⟩ := ht.inv
  replace e (x) : q (c x) = a (s x) := LinearMap.congr_fun e.symm x
  replace H : Htpy R g t fun x => r • c (i x) := ((H.right hi).cast (by simp)).congr (by simp [si])
  have ha : IsHom g a := by simpa [comp_def, e, si] using hq.comp (hc.comp hi)
  have A : Htpy R g (fun x => q (t x)) fun x => r • a x := ((H.left hq).cast (by simp)).congr (by simp [e, si])
  have B := ((A.right hF).cast (zero_add _)).symm.trans (k.trans ((A.left hG).cast (add_zero _)))
  have I := inv.symm.trans ((H.left hv).cast (by simp))
  exact ((I.left (g := a ∘ₗ F) (ha.comp hF)).cast (by simp)).trans (.trans
    (((B.right (f := v ∘ₗ c ∘ₗ i) (hv.comp (hc.comp hi))).cast (by simp)).congr (by simp)) ((I.left (g := G ∘ₗ a) (hG.comp ha)).cast (by simp)).symm)

variable {E : Bool → Type} [∀ b, AddCommGroup (E b)] [∀ b, Module R (E b)] [∀ b, DifferentialGrading (E b)] (j : ∀ b, E b →ₗ[R] Y) (a : ∀ b, E b →ₗ[R] L)

variable (g) in
def pairs : Submonoid (Bool → Module.End R L) where
  carrier := {G | ∃ T : Y →ₗ[R] Y, IsHom 0 T ∧ ∀ b, ∃ F : E b →ₗ[R] E b, IsHom 0 F ∧ IsHom 0 (G b) ∧ (∀ x, j b (F x) = T (j b x)) ∧ Htpy R (-g) (a b ∘ F) (G b ∘ a b)}
  one_mem' := ⟨.id, ⟨fun _ _ => by simp, fun _ => rfl⟩, fun _ => ⟨.id, ⟨fun _ _ => by simp, fun _ => rfl⟩, ⟨fun _ _ => by simp, fun _ => rfl⟩, fun _ => rfl, .refl _⟩⟩
  mul_mem' := fun ⟨T, t, h⟩ ⟨T', t', h'⟩ => ⟨T ∘ₗ T', t.comp t', fun b => by
    obtain ⟨F, f, k, e, H⟩ := h b
    obtain ⟨F', f', k', e', H'⟩ := h' b
    exact ⟨F ∘ₗ F', f.comp f', k.comp k', by simp [e, e'], ((H.right f').cast (zero_add _)).trans ((H'.left k).cast (add_zero _))⟩⟩

theorem exists_factors (m : IsDifferentialGraded R (E true)) (y : IsDifferentialGraded R Y) (l : IsDifferentialGraded R L) {ρ : Y →ₗ[R] Z} (ex : IsHom 0 (j true) ∧ Injective (j true) ∧ Exact (j true) ρ) (hρ : IsHom 0 ρ)
    (sp : ∃ σ : Z →ₗ[R] Y, Deg 0 σ ∧ ∀ x, ρ (σ x) = x) (hj : IsHom 0 (j false)) {a : ∀ b, E b →ₗ[R] M} (ha : IsHom (-g) (a true)) {θ : Y →ₗ[R] M} (hθ : IsHom (-g) θ)
    {ζ : Bool → M →ₗ[R] M} (ed : ∀ b, ∃ c : Rˣ, Htpy R (-g) (θ ∘ j b) (⇑(c.val • ζ b) ∘ a b)) {i} (hi : ρ ∘ₗ j false = i) {r : R}
    (eis : ∃ e : M →ₗ[R] E false, IsHom g e ∧ Htpy R g (i ∘ₗ e) 0 ∧ Htpy R 0 (a false ∘ₗ e) ⇑(r • ζ true))
    {τ : M →ₗ[R] L} {τ' : L →ₗ[R] M} (t : IsHom 0 τ) (t' : IsHom 0 τ') (inv : ∀ x, τ (τ' x) = x) (ξ : Bool → L →ₗ[R] L) (hξ : ∀ b, IsHom 0 (ξ b)) (tw : ∀ b, ξ b ∘ₗ τ = τ ∘ₗ ζ b) :
    ∃ f : L →ₗ[R] L, IsHom 0 f ∧ ∀ G ∈ pairs g j (τ ∘ₗ a ·), Htpy R 0 ⇑(r • (ξ false * G false * ξ true)) ((ξ true * G true) ∘ₗ f) := by
  subst hi
  obtain ⟨e, he, z, val⟩ := eis
  obtain ⟨e', he', H⟩ := exists_pull (g := g) m y l ex hρ sp (u := j false ∘ₗ e ∘ₗ τ') ((hj.comp (he.comp t')).cast (by simp)) ((z.right t').cast (by simp))
  choose c ed using ed
  replace tw (b x) : τ (ζ b x) = ξ b (τ x) := LinearMap.congr_fun (tw b).symm x
  refine ⟨((c false)⁻¹.val * c true) • τ ∘ₗ a true ∘ₗ e', ((t.comp (ha.comp he')).smul l _).cast (by simp), fun G ⟨T, hT, k⟩ => ?_⟩
  choose F hF hG eq k using k
  have key (b) : Htpy R (-g) (fun x => τ (θ (T (j b x)))) fun x => (c b).val • ξ b (G b (τ (a b x))) :=
    .trans (((((ed b).right (hF b)).left t).cast (by simp)).congr (by simp [eq, tw])) ((((k b).left (hξ b)).smul l (c b).val).cast (by simp))
  have A : Htpy R 0 _ _ := (((key false).right he).right t').cast (by simp)
  have B : Htpy R 0 _ _ := (((H.left hT).left hθ).left t).cast (by simp)
  have C : Htpy R 0 _ _ := ((key true).right he').cast (by simp)
  have D : Htpy R 0 _ _ := ((((val.right t').left t).left (hG false)).left (hξ false)).smul l (c false).val
  exact ((D.symm.trans (A.symm.trans (B.trans C))).smul l (c false)⁻¹.val).congr (by simp [tw, inv, smul_smul])

end ArtinAllFields.EF.Rat.CompressionRigidity
