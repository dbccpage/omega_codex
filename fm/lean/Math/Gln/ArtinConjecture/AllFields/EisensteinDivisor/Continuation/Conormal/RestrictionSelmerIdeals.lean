import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Conormal.RestrictionAlgebra
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Conormal.RestrictionArrows
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.SelmerIdeal
namespace ArtinAllFields.EisensteinContinuation₃.IwasawaFiniteMaps
open ArtinSoluble ArtinSoluble.CA Gal Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S : F.Lev} {A A' D k ι m : Type} [CommRing A] [IsCNL A] [CommRing A']
  [IsCNL A'] [CommRing D] [Field k] [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]

theorem Tri.restrict {z : A →+* D} {ρ : MatRep F.G ι D} {N γ} (t : Tri S z ρ N γ) {φ : A' →+* A} [IsLocalHom φ] (fin : φ.Finite) :
    Tri S (z.comp φ) ρ N γ := by
  let _ := z.toAlgebra
  let _ := (z.comp φ).toAlgebra
  obtain ⟨b, c, s, s', e, hb, hc, he, t⟩ := t
  have key {ρ : MatRep F.G ι D} {b s side} (h : IsArrow A S ρ b s side) : IsArrow A' S ρ b s side :=
    ⟨⟨h.mem.mul, (isCont_finite fin fun _ _ => by rfl).1 h.mem.cont, h.mem.unr⟩, h.split⟩
  exact ⟨b, c, s, s', e, key hb, key hc, ⟨he.mul, (isCont_finite fin fun _ _ => by rfl).1 he.cont, he.unr⟩, t⟩

theorem isVersal_restrict {z : A →+* k} {z' : A' →+* k} {ρ ρ' : MatRep F.G ι k} {Z} {φ : A' →+* A} [IsLocalHom φ] (fin : φ.Finite)
    (e : z' = z.comp φ) (e' : ρ' = ρ) (v : letI := z.toAlgebra; IsVersal A S ρ Z) : letI := z'.toAlgebra; IsVersal A' S ρ' Z := by
  subst e e'
  let _ := z.toAlgebra
  let _ := (z.comp φ).toAlgebra
  have key {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : MatRep F.G ι k) : selmerCorank A S ρ = selmerCorank A' S ρ := by
    have c {h : F.G → ι → k} : IsCont A h ↔ IsCont A' h := isCont_finite fin fun _ _ => by rfl
    have : ρ.H1 A S.set (S.set \ E.P) k = ρ.H1 A' S.set (S.set \ E.P) k := Submodule.ext fun _ =>
      ⟨fun h => ⟨h.1, h.2, h.3, h.4, fun w a => c.1 (h.5 w a)⟩, fun h => ⟨h.1, h.2, h.3, h.4, fun w a => c.2 (h.5 w a)⟩⟩
    exact (LinearEquiv.ofEq _ _ this).finrank_eq
  simpa only [IsVersal, key] using v

variable {ρ : MatRep F.G ι A}

omit [IsCNL A] in
theorem selIdeal_res_le (le : F' ≤ F) (S Z) : (ρ.res (L := F'.G) le).selmerDetIdeal A S Z ≤ ρ.selmerDetIdeal A S Z := by
  have h : ∀ x ∈ F'.G, 1 * x * 1⁻¹ ∈ F.G := fun x hx => by rw [inv_one, one_mul, mul_one]; exact le hx
  rw [show ρ.res (L := F'.G) le = ρ.conj 1 h from MonoidHom.ext fun x => congrArg ρ (Subtype.ext (show x.1 = 1 * x * 1⁻¹ by simp))]
  exact Selmer.selIdeal_conj_le ρ 1 h (by simp) (by simp)

variable (hρ : ρ.IsRep A S.set)
include hρ

theorem kida {ψ} (h : F.IsStep F' ψ) (mem : ψ ∈ S.homs (ZMod p)) (α : A →+* D) (p0 : (p : D) = 0) :
    ((ρ.res (L := F'.G) h.le).selmerDetIdeal A S.set (S.set \ E.P)).map α = (ρ.selmerDetIdeal A S.set (S.set \ E.P)).map α ^ p := by
  let _ := α.toAlgebra
  have hZ := IsBalanced.xi F.le S.isLevel
  have e := Selmer.selIdeal_res_pExt (L := F'.K) F.odd hZ h.galois
    (fun w hw g hg => (h.ker ⟨g, hg.2⟩).2 ((S.mem_homs_zmod.1 mem).2.2 w hw _ hg.1)) (hρ.base D) p0
  rw [hρ.selmerDetIdeal_base D hZ, h.relIndex] at e
  exact ((hρ.res (L := F'.G) h.le).selmerDetIdeal_base D (Selmer.balanced_mono hZ h.le)).symm.trans e

theorem Tri.ne_zero [PComplete p A] [PerfectField (IsLocalRing.ResidueField A)] {z : A →+* k} {γ} (t : Tri S z (ρ.map z) True γ)
    (p0 : (p : k) = 0) (hF : F.F1) (hS : S.L1) {B B' : Matrix m m A} {u s u' s'} (h : ArrowsBy S ρ false B u s)
    (h' : ArrowsBy S ρ.dual true B' u' s') (d : S.U₀ → A → k) (hd : ∀ a, d a ∈ Der z ∅)
    (hξ : ∀ (a : S.U₀) g i j, d a (ρ g i j) = (S.kummerClass a g).val * z (ρ g i j)) (eB : B'.map z = (B.map z)ᵀ)
    (vers : ∀ x y, B.map z *ᵥ x = 0 → y ᵥ* B.map z = 0 → (∀ a, y ⬝ᵥ B.map (d a) *ᵥ x = 0) → x = 0 ∨ y = 0) : ∃ a : S.U₀, γ a ≠ 0 := by
  let _ := z.toAlgebra
  have : CharP k p := (CharP.charP_iff_prime_eq_zero Fact.out).2 p0
  obtain ⟨P, H⟩ := exists_form hρ hF hS h h'
  obtain ⟨b, c, t, t', e, hb, hc, he, eq, ne⟩ := t
  obtain ⟨x, hx, x0⟩ := exists_vec h hb
  obtain ⟨y, hy, y0⟩ := exists_vec h' hc
  by_contra! all
  let V := LinearMap.ker (B'.map z).mulVecLin
  have null (y : V) : y.1 ᵥ* B.map z = 0 := by rw [← mulVec_transpose, ← eB]; exact y.2
  let l (x : m → k) : Module.Dual k V := (dotProductBilin k k).flip x ∘ₗ V.subtype
  refine (ne trivial).2 (y0.1 (congrArg Subtype.val (separates (fun a : S.U₀ => l (B.map (d a) *ᵥ x)) (fun a => l (mvec (P a) x))
    (fun y e => Subtype.ext ((vers x y hx.1 (null y) e).resolve_left (mt x0.1 (ne trivial).1))) (fun I r rel y => ?_) ⟨y, hy.1⟩
    fun a => (H hx hy he a a.2.1).symm.trans ((eq a).symm.trans (all a)))))
  obtain ⟨x', e⟩ := (lifts_iff_triple hρ hF hS h r (fun a : I => a.1.1) (fun a => a.1.2.1) (d := ∑ a : I, r a • d a)
    (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hd a))
    (fun g => Matrix.ext fun i j => by simp [hξ, Finset.sum_mul, mul_assoc, RingHom.algebraMap_toAlgebra]) hx.1).2 fun c t' e hc he => by
      obtain ⟨y, hy, -⟩ := exists_vec h' hc
      refine .trans (Finset.sum_congr rfl fun (a : I) _ => ?_) (rel ⟨y, hy.1⟩)
      exact congrArg _ (H (t := fun v => mvec (s v) x) ⟨hx.1, 0, by simp, by simp⟩ hy he a a.1.2.1)
  replace e : _ = y.1 ⬝ᵥ B.map z *ᵥ x' := congrArg (y.1 ⬝ᵥ ·) e
  rw [dotProduct_mulVec _ (B.map z), null, zero_dotProduct,
    show B.map (∑ a : I, r a • d a) = ∑ a : I, r a • B.map (d a) by ext; simp [Matrix.sum_apply]] at e
  simp only [sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul] at e
  exact e

end ArtinAllFields.EisensteinContinuation₃.IwasawaFiniteMaps
