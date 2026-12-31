import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTateUniqueness.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Lemmas
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.PermutedDirectSum

open Matrix Function Module
open ModelCorollaries.Statement (Rep)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Unique.Image
namespace EigP
open FlatP

theorem frame {d : ℕ} (W : Submodule ℂ (Fin d → ℂ)) :
    ∃ (e : ℕ) (B : Matrix (Fin d) (Fin e) ℂ), finrank ℂ W = e ∧ Bᴴ * B = 1 ∧ ∀ v, v ∈ W ↔ ∃ w, B *ᵥ w = v := by
  let L := (WithLp.linearEquiv 2 ℂ (Fin d → ℂ)).symm
  let W' : Submodule ℂ (EuclideanSpace ℂ (Fin d)) := W.map L.toLinearMap
  let b := stdOrthonormalBasis ℂ W'
  have key (w : Fin (finrank ℂ W') → ℂ) : L (of (fun i j => (b j).1 i) *ᵥ w) = (∑ j, w j • b j : W').1 := by
    ext i
    simp [L, mulVec, dotProduct, mul_comm]
  refine ⟨_, of fun i j => (b j).1 i, (L.finrank_map_eq W).symm, ?_, fun v => ⟨fun m => ?_, ?_⟩⟩
  · ext j k
    have := orthonormal_iff_ite.1 b.orthonormal j k
    rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct] at this
    rw [one_apply, ← this]
    simp [mul_apply, dotProduct, mul_comm]
  · refine ⟨b.repr ⟨L v, v, m, rfl⟩, L.injective ?_⟩
    rw [key, b.sum_repr]
  · rintro ⟨w, rfl⟩
    obtain ⟨u, m, e⟩ := (∑ j, w j • b j : W').2
    rw [← key] at e
    exact L.injective e ▸ m

theorem ext_vec {m n : Type} [Fintype n] {M N : Matrix m n ℂ} (h : ∀ v, M *ᵥ v = N *ᵥ v) : M = N :=
  toLin'.injective (LinearMap.ext h)

theorem keep {d e : ℕ} {W : Submodule ℂ (Fin d → ℂ)} {B : Matrix (Fin d) (Fin e) ℂ} (u : Bᴴ * B = 1) (r : ∀ v, v ∈ W ↔ ∃ w, B *ᵥ w = v)
    {M : Matrix (Fin d) (Fin d) ℂ} (h : ∀ v ∈ W, M *ᵥ v ∈ W) : B * (Bᴴ * (M * B)) = M * B := ext_vec fun w => by
  obtain ⟨y, e⟩ := (r _).1 (h _ ((r _).2 ⟨w, rfl⟩))
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← e, mulVec_mulVec y, u, one_mulVec]

section
variable {G : Type} [Group G] [TopologicalSpace G] {d : ℕ} (ρ : Rep G d)

theorem eq_top (i : IrrOn Set.univ ρ) {W : Submodule ℂ (Fin d → ℂ)} (h : ∀ g, ∀ v ∈ W, (ρ g).1 *ᵥ v ∈ W) (n : W ≠ ⊥) : W = ⊤ := by
  obtain ⟨e, B, -, u, r⟩ := frame W
  obtain ⟨c, hc⟩ := i.2 (B * Bᴴ) fun g _ => by
    have a := keep u r (h g)
    have b := congrArg conjTranspose (keep u r (h g⁻¹))
    simp only [val_inv, conjTranspose_mul, conjTranspose_conjTranspose] at b
    show B * Bᴴ * _ = _ * (B * Bᴴ)
    rw [Matrix.mul_assoc, ← b, ← Matrix.mul_assoc _ B Bᴴ, Matrix.mul_assoc Bᴴ _ B, ← Matrix.mul_assoc B, a]
  have c0 : c ≠ 0 := by
    rintro rfl
    have : B = 0 := by rw [← Matrix.mul_one B, ← u, ← Matrix.mul_assoc, hc]; simp
    refine n (eq_bot_iff.2 fun v m => ?_)
    obtain ⟨w, rfl⟩ := (r v).1 m
    simp [this]
  refine eq_top_iff.2 fun v _ => (r v).2 ⟨c⁻¹ • Bᴴ *ᵥ v, ?_⟩
  rw [mulVec_smul, mulVec_mulVec, hc, smul_mulVec, one_mulVec, smul_smul, inv_mul_cancel₀ c0, one_smul]

theorem sub {W : Submodule ℂ (Fin d → ℂ)} (h : ∀ g, ∀ v ∈ W, (ρ g).1 *ᵥ v ∈ W) :
    ∃ τ : Rep G (finrank ℂ W), ∀ g (c : ℂ), (∀ v ∈ W, (ρ g).1 *ᵥ v = c • v) → (τ g).1 = c • 1 := by
  obtain ⟨e, B, rfl, u, r⟩ := frame W
  refine ⟨mkRep (Equiv.refl _) ⟨⟨fun g => Bᴴ * ((ρ g).1 * B), by simp [u]⟩, fun a b => ?_⟩
    (continuous_const.matrix_mul ((continuous_mats ρ).matrix_mul continuous_const)) fun g => ?_, fun g c k => ?_⟩
  · simp only [val_mul, Matrix.mul_assoc, keep u r (h b)]
  · simp [star_eq_conjTranspose, val_inv, Matrix.mul_assoc, -map_inv]
  · have : (ρ g).1 * B = c • B := ext_vec fun w => by rw [← mulVec_mulVec, k _ ((r _).2 ⟨w, rfl⟩), smul_mulVec]
    show Bᴴ * ((ρ g).1 * B) = _
    rw [this, Matrix.mul_smul, u]

theorem common (p : 0 < d) (h : ∀ a b : G, Commute a b) : ∃ (χ : G →* Circle) (v : Fin d → ℂ), Continuous χ ∧ v ≠ 0 ∧ ∀ a, (ρ a).1 *ᵥ v = (χ a : ℂ) • v := by
  have : Nonempty (Fin d) := ⟨⟨0, p⟩⟩
  obtain ⟨W, m⟩ := exists_minimal_of_wellFoundedLT (fun W : Submodule ℂ (Fin d → ℂ) => W ≠ ⊥ ∧ ∀ g, ∀ v ∈ W, (ρ g).1 *ᵥ v ∈ W)
    ⟨⊤, top_ne_bot, fun _ _ _ => trivial⟩
  have := Submodule.nontrivial_iff_ne_bot.2 m.1.1
  have ex (a : G) : ∃ c : ℂ, ∀ v ∈ W, (ρ a).1 *ᵥ v = c • v := by
    obtain ⟨c, hc⟩ := End.exists_eigenvalue ((toLin' (ρ a).1).restrict (m.1.2 a))
    obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    have l : W ≤ W ⊓ End.eigenspace (toLin' (ρ a).1) c := m.2 ⟨(Submodule.ne_bot_iff _).2
      ⟨v.1, ⟨v.2, End.mem_eigenspace_iff.2 (congrArg Subtype.val hv.apply_eq_smul)⟩, fun e => hv.2 (Subtype.ext e)⟩,
      fun g x t => ⟨m.1.2 g x t.1, End.mem_eigenspace_iff.2 (by
        have : (ρ a).1 *ᵥ x = c • x := End.mem_eigenspace_iff.1 t.2
        rw [toLin'_apply, mulVec_mulVec, ← val_mul, (h a g).eq, val_mul, ← mulVec_mulVec, this, mulVec_smul])⟩⟩ inf_le_left
    exact ⟨c, fun x t => End.mem_eigenspace_iff.1 (l t).2⟩
  choose c hc using ex
  obtain ⟨τ, t⟩ := sub ρ m.1.2
  let j : Fin (finrank ℂ W) := ⟨0, finrank_pos⟩
  have tc (a) := t a _ (hc a)
  have cj (a) : c a = (τ a).1 j j := by simp [tc]
  have n (a) : ‖c a‖ = 1 := by
    have := congrFun (congrFun (τ a).2.2 j) j
    rw [tc] at this
    have : c a * star (c a) = 1 := by simpa [mul_comm] using this
    have := congrArg norm this
    rw [norm_mul, norm_star, norm_one] at this
    nlinarith [norm_nonneg (c a)]
  obtain ⟨v, hv, v0⟩ := (Submodule.ne_bot_iff _).1 m.1.1
  refine ⟨⟨⟨fun a => ⟨c a, mem_sphere_zero_iff_norm.2 (n a)⟩, Subtype.ext ?_⟩, fun a b => Subtype.ext ?_⟩, v,
    Continuous.subtype_mk ?_ _, v0, fun a => hc a v hv⟩
  · show c 1 = 1
    simp [cj]
  · show c (a * b) = c a * c b
    rw [cj, val_mul, tc, tc]; simp [mul_comm]
  · rw [funext cj]
    exact (continuous_mats τ).matrix_elem j j
end

variable {G : Cpt} {A : Subgroup G} {d : ℕ} (ρ : Rep G d)

def E (χ : CircleCharacters A) : Submodule ℂ (Fin d → ℂ) := ⨅ a : A, End.eigenspace (toLin' (ρ a.1).1) (χ a : ℂ)
theorem mem_E {χ : CircleCharacters A} {v} : v ∈ E ρ χ ↔ ∀ a : A, (ρ a.1).1 *ᵥ v = (χ a : ℂ) • v := by
  simp only [E, Submodule.mem_iInf, End.mem_eigenspace_iff, toLin'_apply]

theorem indep (h : ∀ a b : A, Commute a b) : iSupIndep (E ρ : CircleCharacters A → _) := by
  refine ((End.independent_iInf_maxGenEigenspace_of_forall_mapsTo (fun a : A => (toLin' (ρ a.1).1 : End ℂ _)) fun a b φ =>
    End.mapsTo_maxGenEigenspace_of_comm ?_ φ).comp (f := fun (χ : CircleCharacters A) a => (χ a : ℂ)) fun χ ψ e => MonoidHom.ext fun a => Subtype.ext (congrFun e a)).mono
    fun χ => iInf_mono fun a => End.eigenspace_le_maxGenEigenspace
  show _ ∘ₗ _ = _ ∘ₗ _
  rw [← toLin'_mul, ← toLin'_mul, ← val_mul, ← val_mul, ← Subgroup.coe_mul, (h b a).eq, Subgroup.coe_mul]

variable [A.Normal]
theorem move (g : G) {χ : CircleCharacters A} {v} (m : v ∈ E ρ χ) : (ρ g).1 *ᵥ v ∈ E ρ (act g χ) := (mem_E ρ).2 fun a => by
  rw [act_apply, ← mulVec_smul, ← (mem_E ρ).1 m, mulVec_mulVec, mulVec_mulVec, ← val_mul, ← val_mul]
  simp [mul_assoc]

theorem back (g : G) (v : Fin d → ℂ) : (ρ g).1 *ᵥ (ρ g⁻¹).1 *ᵥ v = v := by
  rw [mulVec_mulVec, ← val_mul, mul_inv_cancel, val_one, one_mulVec]

theorem map_E (g : G) (χ : CircleCharacters A) : (E ρ χ).map (toLin' (ρ g).1) = E ρ (act g χ) := by
  refine le_antisymm ?_ fun v m => ⟨(ρ g⁻¹).1 *ᵥ v, ?_, back ρ g v⟩
  · rintro _ ⟨v, m, rfl⟩
    exact move ρ g m
  · have := move ρ g⁻¹ m
    rwa [act_act, inv_mul_cancel, act_one] at this

theorem rank_E (g : G) (χ : CircleCharacters A) : finrank ℂ (E ρ (act g χ)) = finrank ℂ (E ρ χ) := by
  have l (g : G) (χ : CircleCharacters A) : finrank ℂ (E ρ (act g χ)) ≤ finrank ℂ (E ρ χ) := map_E ρ g χ ▸ Submodule.finrank_map_le _ _
  have := l g⁻¹ (act g χ)
  rw [act_act, inv_mul_cancel, act_one] at this
  exact le_antisymm (l g χ) this

theorem mul_comm_centre_of_mem_derived (a : DerivedGroupCentre G) (x : G) (m : x ∈ Der G) : x * a.1 = a.1 * x :=
  a.2.1.2 x (Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le.2 fun _ p _ q =>
    mul_mem (mul_mem (mul_mem p q) (inv_mem p)) (inv_mem q)) isClosed_connectedComponent m)

end EigP
open EigP FlatP

theorem s_eig : St_eig := fun G _ d ρ i => by
  have cm (a b : DerivedGroupCentre G) : Commute a b := Subtype.ext (mul_comm_centre_of_mem_derived b a.1 a.2.2)
  obtain ⟨χ, v, c, v0, hv⟩ := common (ρ.comp (incl (DerivedGroupCentre G))) i.1 cm
  have ind := indep ρ cm
  have p : finrank ℂ (E ρ χ) ≠ 0 := fun e => v0 ((Submodule.finrank_eq_zero.1 e).le ((mem_E ρ).2 hv))
  have nb (g : G) : E ρ (act g χ) ≠ ⊥ := fun e => p (by rw [← rank_E ρ g, e, finrank_bot])
  have fin : (Set.range (act · χ)).Finite := (WellFoundedGT.finite_ne_bot_of_iSupIndep ind).subset (by rintro _ ⟨g, rfl⟩; exact nb g)
  obtain ⟨O, hO⟩ : ∃ O : Finset (CircleCharacters (DerivedGroupCentre G)), ∀ ψ, ψ ∈ O ↔ ∃ g, act g χ = ψ := ⟨fin.toFinset, fun ψ => fin.mem_toFinset⟩
  have st (g : G) (ψ) (m : ψ ∈ O) : act g ψ ∈ O := by
    obtain ⟨h, rfl⟩ := (hO ψ).1 m
    exact (hO _).2 ⟨_, (act_act g h χ).symm⟩
  have rk (ψ) (m : ψ ∈ O) : finrank ℂ (E ρ ψ) = finrank ℂ (E ρ χ) := by
    obtain ⟨h, rfl⟩ := (hO ψ).1 m
    exact rank_E ρ h χ
  have top : ⨆ ψ : O, E ρ ψ.1 = ⊤ := by
    refine eq_top ρ i (fun g => ?_) fun e => nb 1 (eq_bot_iff.2 (e ▸ le_iSup (fun ψ : O => E ρ ψ.1) ⟨_, (hO _).2 ⟨1, rfl⟩⟩))
    have : ⨆ ψ : O, E ρ ψ.1 ≤ (⨆ ψ : O, E ρ ψ.1).comap (toLin' (ρ g).1) := iSup_le fun ψ v m =>
      le_iSup (fun ψ : O => E ρ ψ.1) ⟨_, st g _ ψ.2⟩ (move ρ g m)
    exact fun v m => this m
  refine ⟨O, finrank ℂ (E ρ χ), ?_, fun ψ m => ⟨?_, fun g => st g ψ m⟩, fun ψ m => ?_, fun a h => ?_, fun pr => ?_⟩
  · have := (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun ψ : O => E ρ ψ.1)
      (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (ind.comp Subtype.val_injective) top)).finrank_eq
    rw [finrank_directSum, Finset.sum_congr rfl fun ψ _ => rk _ ψ.2] at this
    simpa using this
  · obtain ⟨g, rfl⟩ := (hO ψ).1 m
    refine c.comp (f := fun a => MulAut.conjNormal g⁻¹ a) (continuous_induced_rng.2 ?_)
    show Continuous fun a : DerivedGroupCentre G => g⁻¹ * a.1 * g⁻¹⁻¹
    fun_prop
  · obtain ⟨τ, t⟩ := sub (ρ.comp (incl (Der G))) (W := E ρ ψ) fun x v m => (mem_E ρ).2 fun a => by
      show _ *ᵥ (ρ x.1).1 *ᵥ v = _ • (ρ x.1).1 *ᵥ v
      rw [← mulVec_smul, ← (mem_E ρ).1 m, mulVec_mulVec, mulVec_mulVec, ← val_mul, ← val_mul, mul_comm_centre_of_mem_derived a x.1 x.2]
    rw [← rk ψ m]
    refine ⟨τ, fun a x e => t x _ fun v m => ?_⟩
    show (ρ x.1).1 *ᵥ v = _
    rw [e, (mem_E ρ).1 m]
  · have : ⨆ ψ : O, E ρ ψ.1 ≤ End.eigenspace (toLin' (ρ a.1).1) 1 := iSup_le fun ψ v m => End.mem_eigenspace_iff.2 (by
      rw [toLin'_apply, (mem_E ρ).1 m, h _ ψ.2]; rfl)
    refine Subtype.ext (ext_vec fun v => ?_)
    simpa using End.mem_eigenspace_iff.1 (this (top.ge (Submodule.mem_top (x := v))))
  · obtain ⟨ψ, m, e⟩ := Finset.mem_image.1 (pr (O.image (E ρ)) (ind.sSupIndep_range.mono (by simp))
      (eq_top_iff.2 (top.ge.trans (iSup_le fun ψ => Finset.le_sup (f := id) (Finset.mem_image_of_mem _ ψ.2)))) fun g V m => by
        obtain ⟨ψ, k, rfl⟩ := Finset.mem_image.1 m
        exact map_E ρ g ψ ▸ Finset.mem_image_of_mem _ (st g ψ k))
    refine Finset.card_eq_one.2 ⟨ψ, Finset.eq_singleton_iff_unique_mem.2 ⟨m, fun φ n => by_contra fun ne => ?_⟩⟩
    obtain ⟨g, rfl⟩ := (hO φ).1 n
    have : Disjoint (E ρ (act g χ)) (E ρ ψ) := ind.pairwiseDisjoint ne
    exact nb g (disjoint_top.1 (e ▸ this))

end GeneralLinearForms.Unique.Image
