import Gln.GaussianModel.FormsAsCovers.FibrePowers.Defs
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Fraction.Inclusions

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Count Filter Topology
open Grand.Volume (Exact IsUnits Rep sp)
open Grand.Variety (late)
open scoped Pointwise Grand.Volume

section
variable {F Ω : Lin} [Tensor F] [Tensor Ω] {k₀ : SubField F} {k : SubField Ω} {σ : SitedFieldEmbedding F Ω} {X : Sys F}
  (c : ∀ {ι : Type} [Finite ι] {A : F.Sub ι}, k₀ A → k (σ A))
include c

theorem over_emb (x : X.Over k₀ ⊤) : (sysMap σ X).Over k ⊤ := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨n, -, p⟩ := Sys.over_sys.1 x
  rw [sysMap_sys]; exact Sys.over_sys.2 ⟨c n, trivial, p.trans_eq (σ.toEmb.excess_hom_eq ..).symm⟩

theorem const_emb (x : X.Over k₀ k₀) : (sysMap σ X).Over k k := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨n, a, p⟩ := Sys.over_sys.1 x
  rw [sysMap_sys]; exact Sys.over_sys.2 ⟨c n, c a, p.trans_eq (σ.toEmb.excess_hom_eq ..).symm⟩

variable [Complete F] [Complete Ω] [Products F] [Products Ω] [Exact k₀] [Exact k]

theorem exists_constHom : ∃ f : Op k₀.lin →+* Op k.lin, ∀ a, OpHom.ofFEmb σ (Variety.emb (Op k₀.lin) (Op F) a) = Variety.emb (Op k.lin) (Op Ω) (f a) := by
  choose f e using fun a => (Volume.const_iff k (x := OpHom.ofFEmb σ (Variety.emb (Op k₀.lin) (Op F) a))).1 <| by
    rw [graph_ofFEmb]; exact c ((Volume.const_iff k₀).2 ⟨a, rfl⟩)
  have inj := (Variety.emb (Op k.lin) (Op Ω)).injective
  exact ⟨⟨⟨⟨f, inj (by simp [e])⟩, fun _ _ => inj (by simp [e])⟩, inj (by simp [e]), fun _ _ => inj (by simp [e])⟩, fun a => (e a).symm⟩

theorem Frac.emb {ε N M} (h : Frac (Op k₀.lin) ε N M) : Frac (Op k.lin) ε (N.image (OpHom.ofFEmb σ)) (M.image (OpHom.ofFEmb σ)) :=
  let ⟨f, e⟩ := exists_constHom c; h.map f _ e

theorem rep_emb {S} (r : Rep k₀ X S) : Rep k (sysMap σ X) (S.image (OpHom.ofFEmb σ)) := by
  obtain ⟨f, e⟩ := exists_constHom c
  have t {S T : Finset (Op F)} (l : sp (Op k₀.lin) S ≤ sp _ T) : sp (Op k.lin) (S.image (OpHom.ofFEmb σ)) ≤ sp _ (T.image (OpHom.ofFEmb σ)) :=
    Volume.finsetSpan_le.2 (Finset.forall_mem_image.2 fun s m => map_mem_span_image₂ f (OpHom.ofFEmb σ).toRingHom e (l (Submodule.subset_span m)))
  obtain ⟨z, p, n, ⟨x, d, rfl, ker⟩, a, s⟩ := r
  refine ⟨OpHom.ofFEmb σ z, f p, fun h => n (by simpa [h] using congrArg norm (e p)), ⟨OpHom.ofFEmb σ x, f d, ?_, ?_⟩, by simpa [e] using sep_image (OpHom.ofFEmb σ) a, ?_⟩
  · rw [sysMap_sys, ← range_ofFEmb, e]; exact congrArg _ (Op.ker_map _).symm
  · rw [← e d, ← map_mul]; exact (Op.ker_map _).trans (ker ▸ (Op.ker_map _).symm)
  · simpa only [Finset.image_mul, Finset.image_singleton, e] using (t s.le).antisymm (t s.ge)

end

structure Factor.Ruler (𝓕 : Factor) where
  Q : Val 𝓕.E → ℝ
  polytope : IsPolytope Q
  nonneg : 0 ≤ Q
  big : 0 < Volume.vol 𝓕.numbers Q
  X : ℕ → Sys 𝓕.F
  fills : 𝓕.isUnits.Fills 𝓕.stable X (Toric.points Q)
  bounded : 𝓕.H.Bounded late X

instance (𝓕 : Factor) : Nonempty 𝓕.Ruler :=
  let ⟨_, p, big⟩ := 𝓕.big
  let ⟨X, f, b⟩ := 𝓕.isUnits.exists_fills 𝓕.stable (p.sup .zero) le_sup_right
  ⟨_, p.sup .zero, le_sup_right, big.trans_le (Volume.vol_mono _ p (p.sup .zero) le_sup_left), X, f, b⟩

def Factor.IsBase (𝓕 : Factor) (Z : ℕ → Finset (Op 𝓕.F)) : Prop := ∃ Y, (∀ n, Rep 𝓕.k (Y n) (Z n)) ∧ 1 ≤ Z ∧ 𝓕.H.Negligible late Y

namespace Compositum
variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {J : Type} [Fintype J] {𝓕 : J → Factor} {φ : Flow k} (𝓚 : Compositum 𝓕 φ) {N : ∀ j, Sys (𝓕 j).F} {t : ℝ}

theorem over_prod (h : ∀ j, (N j).Over (𝓕 j).k ⊤) : (𝓚.prod N).Over k ⊤ := 𝓚.prod_apply N ▸ .prod fun j _ => over_emb (𝓚.const j) (h j)

theorem flow_prod (p : 0 < t) (N) : φ.flow t (𝓚.prod N) = 𝓚.prod fun j => (𝓕 j).φ.flow t (N j) := by
  simp only [prod_apply, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  obtain ⟨A, B, e⟩ := (N j).exists_rep
  simp [← e, Flow.flow, 𝓚.flow j p]

theorem prod_single [DecidableEq J] (j) (X : Sys (𝓕 j).F) : 𝓚.prod (Pi.mulSingle j X) = sysMap (𝓚.emb j) X := by
  rw [prod_apply, Finset.prod_eq_single j] <;> simp +contextual

def family (X : ∀ j, ℕ → Sys (𝓕 j).F) : ℕ → Sys Ω := fun n => 𝓚.prod (X · n)

theorem family_mul (X Y) : 𝓚.family (fun j => X j * Y j) = 𝓚.family X * 𝓚.family Y := funext fun _ => map_mul 𝓚.prod _ _

theorem along_family {t : ℚ} (p : 0 < t) (X) : φ.along t (𝓚.family X) = 𝓚.family fun j n => (𝓕 j).φ.flow t (X j n) :=
  funext fun _ => 𝓚.flow_prod (by positivity) _

abbrev ruler (R : ∀ j, (𝓕 j).Ruler) : ℕ → Sys Ω := 𝓚.family fun j => (R j).X

end Compositum
end FormsAsCovers.Powers
