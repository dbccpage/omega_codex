import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.TowerDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.TowerLaws.KidaCongruence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.TowerLaws.ReflectedRoots
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Fields
noncomputable section
namespace ArtinSoluble.L.SliceTheory.Inst
open IsLocalRing Fam
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Λ : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] {L L₁ : LimitField p} {S T : Set (Place p)}

variable (D) in
theorem c_notMem_E₀ : D.c ∉ D.B.E₀ := fun h => D.B.complexConjugation_notMem_E₀ <| (mul_mem_cancel_left h).1 <| D.kF_le
  ⟨mul_mem D.c_mem_F (by simpa using D.F_real 1), (Subgroup.mul_mem_iff_of_index_two D.E.index_eq).2 (iff_of_false D.c_notMem_E (by simpa using D.E.complex 1))⟩

theorem map_coef {G H : Type} [CommGroup G] [TopologicalSpace G] [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] {E : Edge p G} {F : Edge p H} {φ}
    (h : E.IsHom F φ) (a) : Edge.map h (.id Λ) (algebraMap Λ _ a) = algebraMap Λ _ a := by
  rw [IsScalarTower.algebraMap_apply Λ (Iwasawa Λ G), Edge.map_algebraMap]; simp [← IsScalarTower.algebraMap_apply]

theorem z (h : G.Reached D.toR L) : Z.Reached D.toR L := Fld.z ⟨L, h⟩

theorem pReached (h : G.Reached D.toR L) : PReached D L := by
  induction h with
  | K => exact .refl
  | Kω => exact .single ⟨⟨⟨D.Kω_le_K, fun _ h _ => D.conj_mem_Kω (D.K_le_F h)⟩, Z.relIndex_Kω D.toR ▸ Nat.prime_two⟩, .inr (inf_of_le_right D.Kω_le_K).symm⟩
  | step _ a b _ ih => exact ih.tail ⟨⟨a, b.symm ▸ Fact.out⟩, .inl b⟩

variable [D.B.Over L.toSubgroup] [lv : Fact (IsLevel L.toSubgroup S)]

theorem primitive_down [Fact (IsLevel D.K.toSubgroup T)] [Fact (IsLevel L.toSubgroup T)] (le : L ≤ D.K) (sub : S ⊆ T) {Z 𝓛 x} (hZ : T \ S ⊆ Z)
    (h : Through D Z 𝓛 (down D.B le (subset_refl T) (.id Λ) x)) : (down D.B (le_refl L) sub (.id Λ) x).Primitive := by
  obtain ⟨𝔫, _, a, b, c⟩ := h
  refine primitive_map (𝔫 := 𝔫.comap (down D.B le (subset_refl T) (.id Λ))) (fun _ m => a ((Edge.extends_map _ _).mem m)) b _
    (Cl.map_surjective _ sub) ?_ (Cl.ker_map L sub) ?_
  · exact show (⨆ w ∈ pPlaces p, _) ≤ _ from iSup₂_le fun w hw => Subgroup.map_le_iff_le_comap.2 fun g m =>
      ⟨toCl _ T g, Subgroup.mem_iSup_of_mem w (Subgroup.mem_iSup_of_mem hw ⟨g, m, rfl⟩), LevelDescent₂.map_toCl sub g⟩
  · rintro _ ⟨w, hw, g, hg, rfl⟩
    simpa [Cl.map_cl (K := D.K.toSubgroup) le _ hg.2, cl_of_mem (K := D.K.toSubgroup) (le hg.2)] using c w ⟨g, le hg.2⟩ (.inr ⟨hZ hw, hg.1⟩)

variable (𝒯 : Tower D Λ) [IsIso D.B] [IsDomain Λ] {V : Values D.B D.basic}

omit [D.B.Over L.toSubgroup] in
theorem eulerAt (h : Z.Reached D.toR L) {w} (n : w ∉ D.pR) : (𝒯.fam L h).EulerAt (w.prime L) := fun x hx v ⟨_, hg, q⟩ =>
  (𝒯.fam _ h).euler x hx v fun m => n ((D.isGoodModulus_basePlaces.stable.smul_mem_iff (h.le hg)).1 (q ▸ (𝒯.level _ h).subset m))

variable (hV : V.Laws) (prim : Prim D V (𝒯.forms (Z.reached_K _))) (mu : ∃ ζ : Λ, IsPrimitiveRoot ζ p) (h : G.Reached D.toR L) (hS : D.pR ⊆ S)
include hV prim mu hS

omit hV prim mu hS

section
variable {R R' : Type} [CommRing R] [CommRing R'] [Algebra Λ R] [Algebra Λ R'] {P Q F : Bool → R} {m n : ℕ}

variable (p Λ) in
def Cong (P Q : Bool → R) (n : ℕ) : Prop := ∃ (b : Bool → R) (u : Λˣ), b true * b false = algebraMap Λ _ u ∧ ∀ t, (p : R) ∣ Q t - b t * P t ^ n

theorem Cong.map (h : Cong p Λ P Q n) (j : R →+* R') (e : ∀ a, j (algebraMap Λ _ a) = algebraMap Λ _ a) : Cong p Λ (fun t => j (P t)) (fun t => j (Q t)) n :=
  let ⟨b, u, k, d⟩ := h
  ⟨fun t => j (b t), u, by rw [← map_mul, k, e], fun t => by simpa using map_dvd j (d t)⟩

theorem Cong.trans (h : Cong p Λ P Q n) (h' : Cong p Λ Q F m) : Cong p Λ P F (m * n) := by
  obtain ⟨⟨b, u, k, d⟩, b', u', k', d'⟩ := And.intro h h'
  refine ⟨b' * b ^ m, u' * u ^ m, by simp [← k, ← k']; ring, fun t => ?_⟩
  convert (d' t).add (((d t).trans (sub_dvd_pow_sub_pow _ _ m)).mul_left (b' t)) using 1
  simp only [Pi.mul_apply, Pi.pow_apply]; ring
end

end ArtinSoluble.L.SliceTheory.Inst
