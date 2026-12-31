import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.XiElementDefs
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.AnalyticCoordinates
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms.GroupDeterminant
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.SelmerIdeal
noncomputable section
namespace ArtinAllFields.EF.MC.Det
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Matrix
open Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {B : Base p} {F : Fld E} {ι Λ Λ' A A' G n m M : Type} [Fintype ι] [DecidableEq ι]
  [CommRing Λ] [IsCNL Λ] [CommRing Λ'] [IsCNL Λ'] [CommRing A] [CommRing A'] {ρ : MatRep F.G ι Λ} {S T : F.Lev}
  [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [AddCommGroup M] [Module A M]

section
variable {ι : Type} (c : Form G ι A)
def moduleFormValue (z : G → ι → M) : M := c.sum fun a r => r • z a.1 a.2

omit [DecidableEq n] in
theorem mval_mvec_eq_sum_smul (w : G → Matrix ι n A) (x : n → M) : moduleFormValue c (fun g => mvec (w g) x) = ∑ k, c.val (w · · k) • x k := by
  simp only [moduleFormValue, Form.val, Finsupp.sum, mvec, Finset.smul_sum, Finset.sum_smul, mul_smul]; exact Finset.sum_comm
theorem val_push {H : Type} (φ : G → H) (z) : (c.push φ).val z = c.val fun g => z (φ g) :=
  Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])
theorem val_map (a : A →+* A') (z) : (c.map a).val z = c.sum fun i r => a r * z i.1 i.2 := Finsupp.sum_mapRange_index (by simp)
theorem map_val (a : A →+* A') (z) : a (c.val z) = (c.map a).val fun g i => a (z g i) := by
  rw [val_map]; simp [Form.val, map_finsuppSum]
theorem val_eq (z) : c.val z = Finsupp.linearCombination A (Function.uncurry z) c := rfl
omit [DecidableEq n] in
theorem val_comp (X : Matrix ι n A) (z) : (c.comp X).val z = c.val fun g => X *ᵥ z g := by
  rw [val_eq]; simp [Form.comp, map_finsuppSum, Form.val, mulVec, dotProduct, Finset.mul_sum, mul_assoc, -Finsupp.single_mul]
def formValueLinear : (G → ι → A) →ₗ[A] A := ⟨⟨c.val, by simp [Form.val, mul_add]⟩, by simp [Form.val, Finsupp.mul_sum, mul_left_comm]⟩
end

def Cyc (f : Λ →+* A) (ρ : MatRep F.G ι Λ) (c : Conds B F ι A) : Prop := ∀ v i y, (c v i).val (fun g => (cpt ρ v g).map f *ᵥ y - y) = 0

def rows (f : Λ →+* A) (u : Place p × Place p → Matrix ι m Λ) (z : Place p) (c : Conds B F ι A) : Matrix (Idx B F ι) m A :=
  of fun i k => (c i.1 i.2).val fun g a => f (u (z, B.loc F.K i.1.emb g • z) a k)

theorem app_eq (f : Λ →+* A) {D : Matrix n (n ⊕ Idx B F ι) Λ} {u : Place p × Place p → Matrix ι _ Λ} {z} {Δ : (Idx B F ι → F.G × ι) → Λ}
    (h : ∀ g, Δ g = (D.fromRows (.of fun i => u (z, (g i).1 • z) (g i).2)).det) (c : Conds B F ι A) :
    C.Gal.app (f ∘ Δ) c.glue = (fromRows (D.map f) (rows f u z c)).det := by
  rw [C.Gal.app_det (D := D.map f) (fun (g : F.G × ι) k => f (u (z, g.1 • z) g.2 k)) fun g => by
    rw [Function.comp, h, f.map_det, f.mapMatrix_apply, fromRows_map]; rfl]
  congr 2; ext i k
  refine .trans ?_ (val_push (c i.1 i.2) (B.loc F.K i.1.emb) fun g a => f (u (z, g • z) a k))
  simp [Finsupp.linearCombination_apply, Form.val, Finsupp.sum, Conds.glue]

theorem mulVec_rows_eq_moduleFormValue [Algebra Λ A] [Module Λ M] [IsScalarTower Λ A M] (u : Place p × Place p → Matrix ι m Λ) (z : Place p) (c : Conds B F ι A) (x : m → M) :
    mvec (rows (algebraMap Λ A) u z c) x = fun i : Idx B F ι => moduleFormValue (c i.1 i.2) fun g => mvec (u (z, B.loc F.K i.1.emb g • z)) x := by
  refine funext fun i => (mval_mvec_eq_sum_smul (c i.1 i.2) (fun g => (u (z, B.loc F.K i.1.emb g • z)).map (algebraMap Λ A)) x).symm.trans ?_
  simp only [matVec_map_algebraMap]

theorem det_rows [Algebra Λ A] {D : Matrix n (n ⊕ Idx B F ι) Λ} {u Z z z'} (P : Presents (ρ.H1 Λ S.set Z) D u) {c c' : Conds B F ι A} (W : Matrix (Idx B F ι) (Idx B F ι) A)
    (H : ∀ (M : Type) [AddCommGroup M] [Module A M] [Module Λ M] [IsScalarTower Λ A M], ∀ b ∈ ρ.H1 Λ S.set Z M, ∀ v i,
      (moduleFormValue (c' v i) fun g => b (z', B.loc F.K v.emb g • z')) = ∑ k : Idx B F ι, W ⟨v, i⟩ k • moduleFormValue (c k.1 k.2) fun g => b (z, B.loc F.K k.1.emb g • z)) :
    (fromRows (D.map (algebraMap Λ A)) (rows (algebraMap Λ A) u z' c')).det = W.det * (fromRows (D.map (algebraMap Λ A)) (rows (algebraMap Λ A) u z c)).det := by
  rw [C.Gal.ArtinFormalism.det_congr (V := W * rows (algebraMap Λ A) u z c) fun M _ _ x h i => ?_]
  · simpa [fromBlocks_mul_fromRows] using det_mul (fromBlocks 1 0 0 W) (fromRows (D.map (algebraMap Λ A)) (rows (algebraMap Λ A) u z c))
  let _ := Module.compHom M (algebraMap Λ A)
  have : IsScalarTower Λ A M := .of_algebraMap_smul fun _ _ => rfl
  rw [matVec_map_algebraMap] at h
  rw [matVec_mul, mulVec_rows_eq_moduleFormValue, mulVec_rows_eq_moduleFormValue]
  exact H M _ ((P M).mapsTo h) i.1 i.2

theorem factor {I J : Type} [Fintype J] [DecidableEq J] {Φ : Families Λ Λ I ι} {D : Matrix n (n ⊕ J) Λ} {D' : Matrix m (m ⊕ J) Λ} {u u'}
    (P : Presents Φ D u) (P' : Presents Φ D' u') :
    ∃ r, ∀ g : J → I × ι, (fromRows D' (of fun i => u' (g i).1 (g i).2)).det = r * (fromRows D (of fun i => u (g i).1 (g i).2)).det := by
  obtain ⟨y, hy, k : (fun t => mvec (u' t) y) = fun t => mvec (u t) (RowCoker.gen D)⟩ := (P' _).surjOn ((P _).mapsTo (RowCoker.rel D))
  obtain ⟨r, hr⟩ := DetForm.exists_factor_of_span D D' y hy (top_unique (P.span_univ.ge.trans (Submodule.span_le.2 (by
    rintro _ ⟨t, i, rfl⟩
    rw [← RowCoker.matVec_gen, ← congrFun k t]
    exact (Submodule.mem_span_range_iff_exists_fun Λ).2 ⟨_, rfl⟩))))
  exact ⟨r, fun g => hr _ _ (funext fun i => (congrFun₂ k (g i).1 (g i).2).symm)⟩

theorem isReps_new (S T : F.Lev) : IsReps F.G (T.set \ S.set) fun v : ↥(T.primes \ S.primes) => v.1.place :=
  ⟨fun v => (Finset.mem_sdiff.1 v.2).imp T.mem_primes.1 (mt S.mem_primes.2),
    fun w h => ⟨⟨_, Finset.mem_sdiff.2 ⟨T.prime_mem_primes.2 h.1, mt S.prime_mem_primes.1 h.2⟩⟩, F.prime_eq_iff.1 (F.prime_place _).symm⟩,
    fun i j g hg e => Subtype.ext (by simpa using (F.prime_eq_iff.2 ⟨g, hg, e⟩).symm)⟩

variable [B.Over F.G]

theorem two_half (v : B.PrimesAboveP F.K) : 2 * (Module.finrank ℚ_[p] v.K / 2) = Module.finrank ℚ_[p] v.K := by
  have : Fintype.card (Emb p v.K) = ∑ t, (cmType v.K t).card := Finset.card_eq_sum_card_fiberwise (f := ArtinSoluble.L.side) fun _ _ => Finset.mem_univ _
  simpa [Multivectors.AnalyticCoordinates.card_cmType] using this.symm

variable (B F) in
theorem card_halves : Fintype.card (Σ v : B.PrimesAboveP F.K, Half v) = F.G.index / 2 := by
  obtain ⟨e, -⟩ := B.exists_embEquiv F.K
  refine (Nat.div_eq_of_eq_mul_right two_pos ((Nat.card_congr e).symm.trans ?_)).symm
  simp [Finset.mul_sum, two_half]

variable (B) in
include B in
theorem defect {z} (hz : z ∈ tames S) : C.Gal.Defect F.K S.set (tames S) z (F.G.index / 2) :=
  ⟨fun g m => B.complexConjugation_notMem_E₀ (by simpa [mul_assoc] using (Subgroup.normal_of_index_eq_two B.index_E₀).conj_mem' _ (Base.Over.le_E₀ (L := F.G) m) g), S.isLevel,
    fun g m w h => ⟨S.isLevel.1.1 g m w h.1, by simpa [pPlaces] using h.2⟩, fun _ h => h.1, hz, 0, Fin.elim0, ⟨nofun, fun _ h => (h.1.2 h.2).elim, nofun⟩, by simp⟩

variable (h : ρ.IsRep Λ S.set)
include h

theorem exists_isGal (ne : (tames S).Nonempty) : ∃ Δ, IsGal (B := B) ρ S Δ := by
  obtain ⟨z, hz⟩ := ne
  have d := defect B hz
  obtain ⟨ne, σ, _, v, hv, e⟩ := d.exists_reps
  obtain ⟨a, b, D, u, -, P, -, k⟩ := h.exists_presents_dual (K := F.K) d.complex d.level d.stable d.subset ⟨z, hz⟩ ne hv
  refine ⟨_, z, hz, a, _, _, P.reindex (.refl _) (Fintype.equivOfCardEq ?_), fun _ => rfl⟩
  rw [Fintype.card_sum, ← Fintype.card_congr (Equiv.sigmaProdDistrib (Half (B := B) (F := F)) ι), Fintype.card_prod, card_halves]
  simpa [Nat.add_eq_right.1 e] using k.symm

variable (B) in
theorem exists_model (ne : (tames S).Nonempty) : ∃ z ∈ tames S, ∃ (n : ℕ) (D : Matrix (Fin n) (Fin n ⊕ Idx B F ι) Λ) (u : _),
    Presents (ρ.H1 Λ S.set (tames S)) D u ∧ ∀ {A : Type} [CommRing A] (f : Λ →+* A) c, xi f ρ S c = (fromRows (D.map f) (rows f u z c)).det := by
  obtain ⟨z, hz, n, D, u, P, e⟩ := Classical.epsilon_spec (exists_isGal (B := B) h ne)
  exact ⟨z, hz, n, D, u, P, fun f => app_eq f e⟩

theorem model_eq {D : Matrix n (n ⊕ Idx B F ι) Λ} {u z} (P : Presents (ρ.H1 Λ S.set (tames S)) D u) (hz : z ∈ tames S) :
    ∃ w : Λˣ, ∀ {A : Type} [CommRing A] (f : Λ →+* A) c, Cyc f ρ c → xi f ρ S c = f w * (fromRows (D.map f) (rows f u z c)).det := by
  obtain ⟨z', hz', n', D', u', P', e⟩ := exists_model B h ⟨z, hz⟩
  obtain ⟨w, hw⟩ := DetForm.exists_unit (factor P P') (factor P' P)
  refine ⟨w, fun {A} _ f c cyc => ?_⟩
  obtain ⟨_, rfl⟩ : ∃ _ : Algebra Λ A, f = algebraMap Λ A := ⟨f.toAlgebra, rfl⟩
  rw [e, det_rows P (z := z') (c := c) 1 fun M _ _ _ _ b (hb : IsSymbol ..) v i => ?_]
  · rw [det_one, one_mul, ← app_eq _ fun _ => rfl, ← app_eq _ fun _ => rfl, ← C.Gal.app_mul]
    exact congrArg (C.Gal.app · _) (funext fun g => (congrArg _ (hw fun i => ((z', (g i).1 • z'), (g i).2))).trans (map_mul ..))
  have st (g : F.G) {z} (m : z ∈ tames S) : g • z ∈ tames S := (defect B hz).stable g g.2 z m
  have key (g : F.G) : b (z, g • z) = b (z', g • z') + mvec ((ρ g).map (algebraMap Λ A) - 1) (b (z', z)) := by
    show _ = _ + DetForm.act _ _
    rw [DetForm.act_sub, DetForm.act_one, show DetForm.act ((ρ g).map (algebraMap Λ A)) (b (z', z)) = _ from
      (matVec_map_algebraMap ..).trans (hb.equiv g z' z).symm, ← add_sub_assoc, hb.add _ hz' _ (st g hz') _ (st g hz), ← hb.add _ hz' _ hz _ (st g hz)]
    abel
  have zero : (moduleFormValue (c v i) fun g => mvec ((cpt ρ v g).map (algebraMap Λ A) - 1) (b (z', z))) = 0 := by
    rw [mval_mvec_eq_sum_smul]
    refine Finset.sum_eq_zero fun k _ => smul_eq_zero_of_left (.trans (congrArg _ ?_) (cyc v i (Pi.single k 1))) _
    ext; simp [one_apply, Pi.single_apply]
  rw [Fintype.sum_eq_single ⟨v, i⟩ fun k ne => by rw [one_apply_ne' ne, zero_smul], one_apply_eq, one_smul]
  simp only [moduleFormValue, key, Pi.add_apply, smul_add, Finsupp.sum_add, add_eq_left]; exact zero

end ArtinAllFields.EF.MC.Det
