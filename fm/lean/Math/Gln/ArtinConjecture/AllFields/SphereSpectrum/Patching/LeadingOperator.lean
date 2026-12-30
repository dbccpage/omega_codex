import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.SphericalOperator
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.PatchedLink
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace ArtinAllFields.SphereSpectrum.Pat
open Ch
namespace Word
open Tate SmithTheory
variable {p : ℕ}

theorem lead_corner {F M L P Q : CyclicComplex p} {M₀ P₀ Q₀ : Type} [AddCommGroup M₀] [DifferentialGrading M₀] [AddCommGroup P₀] [DifferentialGrading P₀] [AddCommGroup Q₀] [DifferentialGrading Q₀] {ε z y π i b s o}
    (hε : IsEquivariantChainMap F M ε) (hz : IsEquivariantChainMap F F z) (hy : IsEquivariantChainMap F L y) (hπ : IsEquivariantChainMap L P π) (hi : IsEquivariantChainMap M Q i) (hb : IsEquivariantChainMap L Q b) (hs : IsEquivariantChainMap P Q s) (ho : IsEquivariantChainMap P M o)
    (qb : IsQuasiIsomorphism b) (qπ : IsQuasiIsomorphism π) (t₁ : EquivariantHomotopy F Q) (e₁ : ∀ x, i (ε x) - b (y x) = d (t₁.h x) + t₁.h (d x))
    (t₂ : EquivariantHomotopy F M) (e₂ : ∀ x, o (π (y x)) - ε (z x) = d (t₂.h x) + t₂.h (d x)) (t₃ : EquivariantHomotopy L Q) (e₃ : ∀ x, b x - s (π x) = d (t₃.h x) + t₃.h (d x))
    {r : M →+ M₀} {rP : P →+ P₀} {rQ : Q →+ Q₀} {i₀ s₀ o₀} {z₀ : M₀ → M₀} (ki : IsBrauerMap M r rQ i i₀) (ks : IsBrauerMap P rP rQ s s₀) (ko : IsBrauerMap P rP r o o₀)
    (cor : IsQuasiIsomorphism s₀ ∧ ∀ y x, d y = 0 → d x = 0 → cl (s₀ y) = cl (i₀ x) → cl (o₀ y) = cl (z₀ x)) (n a v x) (l : Lead M r a (hε.map n v) x) :
    Lead M r a (hε.map n (hz.map n v)) (z₀ x) := by
  have e (v) : hb.map n v = hs.map n (hπ.map n v) := by
    obtain ⟨v, rfl⟩ := L.cls_surj v
    exact IsEquivariantChainMap.square (X := L) ⟨.id, fun _ => rfl⟩ hb hπ hs t₃ e₃ (L.cls v)
  have inj := (hb.bijective_map_of_quasiIso qb n).1
  rw [funext e] at inj
  have l' := l.map hi ki
  rw [hε.square hi hy hb t₁ e₁, e] at l'
  obtain ⟨y, l', c⟩ := ks.lead hs cor.1 (.of_comp_right (g := hπ.map n) inj (hπ.bijective_map_of_quasiIso qπ n).2) l'
  rw [← (hy.trans hπ).square ho hz hε t₂ e₂, hy.map_trans hπ]
  exact (l'.map ho ko).congr (cor.2 y x (l'.cyc ks.src) (l.cyc ki.src) c)

theorem word_smul {R α M : Type} [CommRing R] [AddCommGroup M] [Module R M] (u : R) (z : α → Module.End R M) (w : List α) :
    (w.map (u • z ·)).prod = u ^ w.length • (w.map z).prod := by
  induction w <;> simp [*, smul_smul, pow_succ]

variable [Fact p.Prime] [StableData p] [Stable p] [StableOps p] [StableUniv p] {J K ι κ : Type} [SmallCategory J] [SmallCategory K] {A B α : ι → Type}
  [∀ i, CommRing (A i)] [∀ i, Algebra (ZMod p) (A i)] [∀ i, CommGroup (B i)] [Field κ] [Algebra (ZMod p) κ] {β : ∀ i, B i →* A i} (ξ : (∀ i, A i) →+* κ)
  (e : Per p (J × SingleObj κˣ)) (he : e.c.2 = (1 : κˣ))
include he

section
variable (X X' : ∀ i, Obj p (β i) J) {f : ∀ i, (X i).obj e.j.1 →ₗ[A i] (X' i).obj e.j.1} {M N : ∀ i, DGModule (A i)} {r : ∀ i, (X i).obj e.j.1 →ₗ[A i] M i}
  {r' : ∀ i, (X' i).obj e.j.1 →ₗ[A i] N i}

theorem g_eq : (cc (unitsPatchedComplex ξ X) e).g = pat.map ξ 0 fun i => (X i).map e.c.1 := funext fun x =>
  (congrArg (fun a : κˣ => (a : κ) • pat.map ξ 0 (fun i => (X i).map e.c.1) x) he).trans (one_smul κ _)

theorem cMap_patched_map (h : ∀ i, EqHom ((X i).map e.c.1) ((X' i).map e.c.1) (f i)) : IsEquivariantChainMap (cc (unitsPatchedComplex ξ X) e) (cc (unitsPatchedComplex ξ X') e) (pat.map ξ 0 f) :=
  have k := pat.eqHom ξ (fun i => ((X i).isHom _).deg) h
  ⟨.of k.1, by rw [g_eq ξ e he X, g_eq ξ e he X']; exact k.eqv⟩

theorem tate_br_patched_map (k : ∀ i, IsPerm p ((X i).map e.c.1) (r i)) : Tate.Br (cc (unitsPatchedComplex ξ X) e) (pat.map ξ 0 r).toAddMonoidHom :=
  .of (cc (unitsPatchedComplex ξ X) e) (g_eq ξ e he X) (pat.isPerm ξ k)

theorem short_patched_of_bdd {b} (k : ∀ i, Bdd ((X i).map e.c.1) b) : Short (cc (unitsPatchedComplex ξ X) e) b :=
  .of (cc (unitsPatchedComplex ξ X) e) (g_eq ξ e he X) (pat.bdd ξ (fun i => ((X i).isHom _).deg) k)

theorem isBrauerMap_patched_map {f₀ : ∀ i, M i →ₗ[A i] N i} (k : ∀ i, IsPerm p ((X i).map e.c.1) (r i)) (k' : ∀ i, IsPerm p ((X' i).map e.c.1) (r' i))
    (h : ∀ i, EqHom ((X i).map e.c.1) ((X' i).map e.c.1) (f i)) (ind : ∀ i, Induces ((X i).map e.c.1) (r i) (r' i) (f i) (f₀ i)) :
    IsBrauerMap (cc (unitsPatchedComplex ξ X) e) (Y := cc (unitsPatchedComplex ξ X') e) (pat.map ξ 0 r).toAddMonoidHom (pat.map ξ 0 r').toAddMonoidHom (pat.map ξ 0 f) (pat.map ξ 0 f₀) :=
  ⟨tate_br_patched_map ξ e he X k, tate_br_patched_map ξ e he X' k', .of (pat.isHom_map fun i => (ind i).isHom (k i) (k' i) (h i).eqv (h i).1), by
    rw [g_eq ξ e he X]; exact pat.induces ξ k k' (fun i => (h i).deg) (fun i => (h i).eqv) ind⟩

theorem exists_homotopy_patched_map {f' : ∀ i, (X i).obj e.j.1 →ₗ[A i] (X' i).obj e.j.1} (h : ∀ i, EqHtpy (A i) ((X i).map e.c.1) ((X' i).map e.c.1) (f i) (f' i)) :
    ∃ t : EquivariantHomotopy (cc (unitsPatchedComplex ξ X) e) (cc (unitsPatchedComplex ξ X') e), ∀ x, pat.map ξ 0 f x - pat.map ξ 0 f' x = d (t.h x) + t.h (d x) := by
  obtain ⟨t, deg, k⟩ := pat.eqHtpy ξ (fun i => ((X i).isHom _).deg) h
  exact ⟨⟨t.toAddMonoidHom, deg, by rw [g_eq ξ e he X, g_eq ξ e he X']; exact fun x => (k x).1⟩, fun x => (k x).2⟩
end

variable {ξ} {pt : Patchable p β (Units.coeHom κ) ξ} {Y : ∀ i, Layer p (β i) J (α i)} {Y₀ : ∀ i, Layer p (β i) K (α i)} {w : ∀ i, List (α i)}

set_option maxHeartbeats 800000 in
theorem Oper.diag (O : Oper pt Y w) {j₀ : K} {r : ∀ i, (Y i).X.obj e.j.1 →ₗ[A i] (Y₀ i).X.obj j₀} (h : ∀ i, (Y₀ i).Reduces (Y i) j₀ e.c.1 (r i))
    (int : ∃ h, ξ h ≠ 0 ∧ ∀ i, Isog (h i) ((Y₀ i).ι j₀)) : ∃ u : κ, IsUnit u ∧ ∀ n a v x,
      Lead (cc (unitsPatchedComplex ξ fun i => (Y i).X) e) (pat.map ξ 0 r).toAddMonoidHom a ((cmap' O.R.isMap e).map n v) x →
      Lead (cc (unitsPatchedComplex ξ fun i => (Y i).X) e) (pat.map ξ 0 r).toAddMonoidHom a ((cmap' O.R.isMap e).map n ((cmap' O.sph.isMap e).map n v))
        (u • patchedOperator₂ ξ Y₀ w j₀ x) := by
  choose r' t u k k' ind ht sec f hf hh br using h
  obtain ⟨c, uc, int⟩ := int
  refine ⟨ξ fun i => (u i : A i) ^ (w i).length, (Pi.isUnit_iff.2 fun i => (u i).isUnit.pow _).map ξ, ?_⟩
  have cor := corner ξ w (L := fun i => (Y₀ i).X.obj j₀) (π := fun _ => .id) (f := fun i => (Y₀ i).ι j₀)
    (Z := fun i a => (u i : A i) • (Y₀ i).Z a j₀ ∘ₗ t i) (z := fun i a => (u i : A i) • (Y₀ i).z a j₀) (fun _ => .id) (fun i => (Y₀ i).lι.isHom j₀)
    (fun i a => ((Y₀ i).isHom a j₀).smul (DGModule.isDG _) (u i : A i)) uc.isUnit int
    fun i a => ((((Y₀ i).htpy a j₀).right (ht i)).smul (DGModule.isDG _) (u i : A i)).congr fun x => by simp [sec]
  simp only [word_smul, pat.map₀_smul, LinearMap.comp_id] at cor
  let M i := (Y i).X
  let L i := powerObj (w i) (Y i).R
  let P i := powerObj (w i) (Y i).X
  let Q i := powerObj (w i) (Y i).X'
  have hι i : EqHom ((Y i).X.map e.c.1) ((Y i).X'.map e.c.1) ((Y i).ι e.j.1) := ⟨(Y i).lι.isHom _, (Y i).lι.nat _⟩
  have hπ i : EqHom ((L i).map e.c.1) ((P i).map e.c.1) (blockDiagonalMap (w i) ((Y i).π e.j.1)) :=
    ⟨isHom_diagonal _ ((Y i).lπ.isHom _), fun x => funext fun m => (Y i).lπ.nat _ _⟩
  have hi i := eqHom_diagonal_inn (w i) (hι i)
  have hs i := equivariant_hom_bidiagonal (w i) (hι i) (hf i)
  have hb i := equivariant_hom_bidiagonal (w i) (σ := (Y i).R.map e.c.1) (τ := (Y i).X'.map e.c.1) (f := (Y i).ι e.j.1 ∘ₗ (Y i).π e.j.1) (Z := ((Y i).Z · e.j.1))
    ⟨(hι i).1.comp ((Y i).lπ.isHom _), fun x => (congrArg ((Y i).ι e.j.1) ((Y i).lπ.nat e.c.1 x)).trans ((hι i).eqv _)⟩
    fun a => ⟨((Y i).isLinearDiagramMap_Z a).isHom _, ((Y i).isLinearDiagramMap_Z a).nat _⟩
  have ho i : EqHom ((P i).map e.c.1) ((M i).map e.c.1) (out (w i) (.id : (Y i).X.obj e.j.1 →ₗ[A i] _)) := ⟨isHom_out _ .id, fun _ => rfl⟩
  have kP i := isPerm_diagonal (w i) (k i)
  have kQ i := isPerm_diagonal (w i) (k' i)
  obtain ⟨t₁, n₁, e₁⟩ := O.left
  obtain ⟨t₂, n₂, e₂⟩ := O.right
  obtain ⟨t₃, e₃⟩ := exists_homotopy_patched_map ξ e he L Q fun i => equivariant_homotopy_bidiagonal (w i) ((Y i).ι e.j.1) (hh i)
  have ki := isBrauerMap_patched_map ξ e he M Q k kQ hi fun i => induces_blockInclusion (w i) (ind i)
  have ks := isBrauerMap_patched_map ξ e he P Q kP kQ hs fun i => induces_bidiagonal (w i) (Z₀ := fun a => (u i : A i) • (Y₀ i).Z a j₀ ∘ₗ t i) (ind i) (br i)
  have ko := isBrauerMap_patched_map ξ e he P M (f₀ := fun i => out (w i) (.id : (Y₀ i).X.obj j₀ →ₗ[A i] _)) kP k ho fun _ _ _ => rfl
  have key := lead_corner (cmap' O.R.isMap e) (cmap' O.sph.isMap e) (cmap' O.isMap e) (cMap_patched_map ξ e he L P hπ) (cMap_patched_map ξ e he M Q hi)
    (cMap_patched_map ξ e he L Q hb) (cMap_patched_map ξ e he P Q hs) (cMap_patched_map ξ e he P M ho) (O.qis e.j.1)
    (pat.isEquiv ξ fun i => isEquiv_diagonal (w i) (isEquiv_π (Y i) e.j.1)).qis (hty n₁ e) (e₁ e.j) (hty n₂ e)
    (fun x => by rw [← pat.map₀_comp ξ fun i => (hπ i).deg]; exact e₂ e.j x) t₃
    (fun x => by rw [← pat.map₀_comp ξ fun i => (hπ i).deg]; exact e₃ x) ki ks ko cor
  exact key

end Word

end ArtinAllFields.SphereSpectrum.Pat
