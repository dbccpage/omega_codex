import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.ClassGroupTwists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.GaussianAlgebra
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.LeadingForms.CoefficientArcs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Purity
noncomputable section
namespace ArtinSoluble.L.Purity₂.Mod.Point
open Filter Topology

theorem GaussianLeadingForm.limit {C ρ X : Type} [NormedField C] {M : ρ → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module C (M i)] (l : Filter X) [l.NeBot]
    (z : X → MultilinearMap C M C) (h : ∀ x, ∃ a, Tendsto (z · x) l (𝓝 a)) : ∃ F : MultilinearMap C M C, ∀ x, Tendsto (z · x) l (𝓝 (F x)) := by
  choose F h using h
  exact ⟨⟨F, fun m i x y => tendsto_nhds_unique (h _) (by simpa only [MultilinearMap.map_update_add] using (h _).add (h _)),
    fun m i c x => tendsto_nhds_unique (h _) (by simpa only [MultilinearMap.map_update_smul] using (h _).const_smul c)⟩, h⟩

variable {p : ℕ} [Fact p.Prime] {C : Type} [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C]
  [IsUltrametricDist C] [CompleteSpace C] {D : Setting p} {V : Fam.Values D.B D.basic} {𝔏 : Multivectors.Locals p} {O : Fam.Coef p} {ι : O.WW →+* C}
  (P : Point V 𝔏 ι) {L : LimitField p} [D.B.Over L.toSubgroup] {T : Set (Place p)} {χ ψ : 𝔾 p → Cˣ} {b : Bool} {χ₀ ψ₀ : Chars (Cl L.toSubgroup T) C}

theorem GaussianLeadingForm.z_tame (h : P.Ok L.toSubgroup) (k : IsTwistOnBranch D χ b χ₀) (good : ∀ v, Multivectors.Good (P.blk h b χ₀ v)) (e : ∀ g : L.toSubgroup, ψ g = ψ₀ (toCl _ T g))
    (tame : ∀ w ∈ pPlaces p, ∀ g ∈ w.D, g ∈ L → ψ g = 1) (x) :
    P.z L.toSubgroup T (χ * ψ) x = (P.mv h b).z T (χ₀ * ψ₀) _ (P.E.pos (P.blk h b χ₀) x) := by
  have : P.blk h b (χ₀ * ψ₀) = P.blk h b χ₀ := funext fun v => (P.isBlk_blk h (k.mul e)).unique (P.isBlk_blk h k) fun l m s => by
    simp [tame _ (D.B.place_mem v.emb) l s m]
  rw [P.z_eq h (k.mul e), form, if_pos (this ▸ good)]
  exact congrArg (fun δ => (P.mv h b).z T (χ₀ * ψ₀) δ (P.E.pos δ x)) this

variable [IsAlgClosed C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [Fam.IsIso D.B] [NormedAlgebra ℚ_[p] C] {I κ : Type} [Fintype I] [DecidableEq I]
  [Fintype κ] [DecidableEq κ] {w : κ → Marked p} {y : Finset κ → Cl L.toSubgroup T →ₜ* Multiplicative ℤ_[p]}

theorem pureAt {Z : Sys p C} {E : Purity₂.Site Z I} (h : P.Ok L.toSubgroup) (f : E.Fld L.toSubgroup) (hZ : Z.toPreSys = P.pre)
    (t : E.Thru χ) (r : E.Reps L.toSubgroup w) (sp : ∀ i, (w i).φ ∈ L)
    (g : E.Gauss L.toSubgroup χ w) (hT : E.T = T) (k : IsTwistOnBranch D χ b χ₀) (good : ∀ v, Multivectors.Good (P.blk h b χ₀ v))
    (tame : ∀ J, ∀ v ∈ pPlaces p, ∀ g ∈ v.D, g ∈ L → y J (cl _ _ g) = 1) (hτ : ∀ J i, y J (cl _ _ (w i).τ) = .ofAdd (if i ∈ J then 1 else 0))
    (hφ : ∀ J i, y J (cl _ _ (w i).φ) = .ofAdd (if i ∈ J then 0 else -1)) :
    ∃ F : _ → Multivectors.Multi (P.blk h b χ₀), LagrangianBundles.PureAt ((P.mv h b).z T) y χ₀ F := by
  obtain ⟨Z⟩ := Z
  obtain rfl : Z = P.pre := hZ
  have hom (J) : IsHom L.toSubgroup T fun g => (y J (cl _ _ g)).toAdd :=
    ⟨fun a i b j => by rw [cl_mul i j, map_mul]; rfl,
      continuousOn_iff_continuous_restrict.2 ((continuous_toAdd.comp (map_continuous ((y J).comp (toCl _ T)))).congr
        fun g => congrArg (fun a => (y J a).toAdd) (cl_coe g).symm),
      fun v n g i j => by rw [cl_eq_one_of_mem_I n i, map_one]; rfl⟩
  have key (x) (hx : Inv L.toSubgroup x) : ∃ A, E.IsLead L.toSubgroup χ w x A ∧ ∀ J,
      Crys.Lead (fun ξ => (P.mv h b).z T (χ₀ * ξ.comp (y J)) _ (P.E.pos (P.blk h b χ₀) x)) (Fintype.card κ) (A J) := by
    obtain ⟨A, a, c⟩ := Purity₂.Site.exists_corners f t r sp hx
    rw [hT] at c
    exact ⟨A, a, fun J => (c J _ (hom J) (tame J) (hτ J) (hφ J)).congr fun ξ _ => GaussianLeadingForm.z_tame P h k good
      (fun g => congrArg (ξ.comp (y J)) (cl_coe g)) (fun v m g i j => by simp [tw, tame J v m g i j]) x⟩
  have blk := P.isBlk_blk h k
  clear good
  generalize P.blk h b χ₀ = δ at *
  generalize (P.mv h b).z T = z at *
  have (J : Finset κ) : ∃ F : Multivectors.Multi δ, ∀ x, Crys.Lead (fun ξ => z (χ₀ * ξ.comp (y J)) δ x) (Fintype.card κ) (F x) :=
    GaussianLeadingForm.limit (Crys.Disc.centre p C) (fun ξ => (ξ.t ^ Fintype.card κ)⁻¹ • z (χ₀ * ξ.comp (y J)) δ) fun x => by
      obtain ⟨x, i, rfl, -⟩ := P.E.exists_pt blk x
      exact (key x i).elim fun A a => ⟨_, a.2 J⟩
  choose F lead using this
  refine ⟨F, fun J x => Tendsto.congr (fun _ => inv_mul_eq_div _ _) (lead J x), fun s => ?_⟩
  suffices ∀ [DecidableEq (Multivectors.Slot D.basic.N fun v : D.B.PrimesAboveP L => v.K)], LagrangianBundles.IsGauss LagrangianBundles.blockOf fun J a => F J fun r => s r.1 r.2.1 (a r) by
    exact @this (_)
  intro _
  obtain ⟨φ, row, pos⟩ := P.E.exists_dual_rows blk
  choose e col pr using P.E.exists_col_of blk
  obtain ⟨c, G₀, G₁, G₂, det⟩ := g _ _ φ row
  obtain ⟨a₀, -⟩ := (mem_E₀_iff (B := D.B) (N := D.basic.N) L ⟨1, 0, Nat.succ_pos _⟩).1 (one_mem _)
  refine isGauss_of_det a₀ c G₀ G₁ (fun v j => G₂ (P.E.pre.slot ⟨v.1.emb, v.2⟩) (e v.1 v.2 (s v.1 v.2 j))) fun a t u => ?_
  have co (i : Multivectors.Slot D.basic.N fun v : D.B.PrimesAboveP L => v.K) := (col i.1 i.2.1 (s i.1 i.2.1 (a i))).smul u
  obtain ⟨A, l, q⟩ := key _ (Inv.sum (S := .univ) fun i _ => (row i).inv_smul (co i))
  have eA (J) : A J = u ^ Fintype.card (Multivectors.Slot D.basic.N fun v : D.B.PrimesAboveP L => v.K) * F J fun r => s r.1 r.2.1 (a r) := by
    rw [(q J).unique (lead J _), show P.E.pos δ _ = _ from funext (pos _ fun i => (co i).mem)]
    simp only [Pi.smul_apply, LinearMap.map_smul, pr]
    rw [MultilinearMap.map_smul_univ, Finset.prod_const]; rfl
  simpa only [LinearMap.map_smul, G.ev, eA, Finset.mul_sum, mul_assoc, LagrangianBundles.blockOf] using det _ A co l t

end ArtinSoluble.L.Purity₂.Mod.Point
