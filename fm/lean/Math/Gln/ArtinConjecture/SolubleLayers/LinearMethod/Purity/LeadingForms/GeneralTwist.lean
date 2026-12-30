import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.LeadingForms.Tower
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.PurityWithLines
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.StablePair
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinSoluble.L.Purity₂
open Filter Chars PurityLeadingForms PreBlocks

namespace PurityLeadingForms
variable {k Γ I : Type} [Field k] [Group Γ] [Fintype I] [DecidableEq I] {B : Blocks k Γ} {L : Subgroup Γ} {χ : Γ → kˣ} {f : B.Pt → k} {x : B.Pt} {G : B.Mat}

theorem gaussian_of (h : B.IsForm L χ f) (hx : Inv L x) (l : B.Lifts L χ .univ f x G) : B.Gaussian L χ .univ f := by
  intro y hy ne
  obtain ⟨d, m, e⟩ := h.exists_dir (T := .univ) (hy.sub hx) fun _ n => (n trivial).elim
  obtain ⟨G, l⟩ := have := h.finite; l.move h.isChar m (by rwa [← e x hx, add_sub_cancel])
  exact pull l id .id .id .id (fun _ _ => rfl) (fun _ a _ _ b c => ⟨a, b, c⟩) fun u m => by
    rw [LinearMap.id_apply, add_right_comm, ← e _ (hx.add (dirs_le_pts m)), add_right_comm, add_sub_cancel]

theorem exists_det (g : B.Gaussian L χ .univ f) (s : I → B.S) (φ : I → B.X → k) (row : ∀ i, B.IsRow L χ (s i) (φ i)) :
    ∃ (c : k) (G₀ : Matrix I I k) (G : B.Mat), ∀ e : I → B.Pt, (∀ i, B.IsCol L χ (s i) (e i)) →
      f (∑ i, φ i • e i) = c * (G₀ + .of fun i j => G (s i) (e i) (φ j)).det := by
  by_cases! z : ∀ e : I → B.Pt, (∀ i, B.IsCol L χ (s i) (e i)) → f (∑ i, φ i • e i) = 0
  · exact ⟨0, 0, 0, by simpa using z⟩
  obtain ⟨u, hu, ne⟩ := z
  obtain ⟨G, l⟩ := g _ (.sum fun i _ => (row i).inv_smul (hu i)) ne
  refine ⟨f (∑ i, φ i • u i), 1 - .of fun i j => G (s i) (u i) (φ j), G, fun e col => ?_⟩
  have q := (Fintype.equivFin I).symm
  rw [← Matrix.det_submatrix_equiv_self q]
  convert l _ (fun i => s (q i)) (fun i => φ (q i)) (fun i => e (q i) - u (q i)) fun i => ⟨trivial, row _, (B.colSpace L χ _).sub_mem (col _) (hu _)⟩ using 2
  · rw [q.sum_comp fun i => φ i • (e i - u i)]; simp [smul_sub]
  · congr 1; ext; simp [Matrix.one_apply]; ring

theorem reach_two (h : L.index ∣ 2) : Reach ⊤ L := by
  obtain h | h := (Nat.dvd_prime Nat.prime_two).1 h
  · rw [Subgroup.index_eq_one.1 h]; exact .refl
  refine .single ⟨le_top, Subgroup.commutator_le.2 fun a _ b _ => ?_⟩
  simp only [commutatorElement_def, Subgroup.mul_mem_iff_of_index_two h, inv_mem_iff]; tauto
end PurityLeadingForms

namespace Site
variable {p : ℕ} [hp : Fact p.Prime] {C ι κ σ : Type} [NontriviallyNormedField C] [CompleteSpace C] [IsUltrametricDist C] [IsAlgClosed C]
  [NormedAlgebra ℚ_[p] C] [CharZero C] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] {Z : Sys p C} {E : Site Z ι}
  {N M L : Subgroup Z.K.toSubgroup} {χ : 𝔾 p → Cˣ} {y : 𝔾 p → σ → ℤ_[p]} {w : κ → Marked p} {x : Bool → Z.B.Pt} (U : NonvanishingEigenfunction Z.B Z.K.toSubgroup χ)

theorem Aux.un {N M} (a : E.Aux N M) (h : E.Thru χ) : Nonempty (NonvanishingEigenfunction Z.B Z.K.toSubgroup χ) :=
  let ⟨u, n, e⟩ := exists_eig_all h.twist.isChar fun (r : Z.B.X) g _ s => a.free g r s ▸ h.twist.isChar.map_one
  ⟨u, n, fun g => e g g.2, h.twist.isChar⟩

theorem orb_line {z z' : E.Q} : (.inr z : Z.B.S ⊕ E.Q) ∈ orb L (.inr z') ↔ z.1.w ∈ z'.1.w.prime (up L) := by
  rw [inr_mem_orbit_inr_iff, ← orb_val, orb_iff up_le z'.2 z.2]

theorem Reps.represents (r : E.Reps (up L) w) : (U.lines E.Q).Represents L fun i => .inr ⟨_, r.mem i⟩ :=
  ⟨fun _ => ⟨_, rfl⟩, fun _ _ m => r.inj (orb_val.2 (inr_mem_orbit_inr_iff.1 m)), by rintro _ ⟨z, rfl⟩; exact (r.reps.surj _ (w_mem z.2)).imp fun _ m => orb_line.2 m⟩

theorem IsLead.F {x A} (h : E.IsLead (up L) χ w x A) (f : E.Fld (up L)) (r : E.Reps (up L) w) (t : κ → C) :
    E.F χ L 1 (blk _ x + ∑ i, t i • (U.lines E.Q).unit L (.inr ⟨_, r.mem i⟩)) = G.ev A t := by
  have i := inv_snd (dirs_le_pts (StableLifts.sum_smul_unit_mem_dirs (L := L) (U.lines E.Q) (r.represents U).mem t))
  rw [F_one, both, map_add, snd_blk, zero_add]
  convert h.form f r (slope_of i) using 2
  · simp [U.unit_eq]
  ext j
  rw [map_sum, Finset.sum_apply, Fintype.sum_eq_single j fun i n => ?_]
  · simp [U.unit_eq, lin, mem_orb_self]
  · simp [U.unit_eq, lin, ← orb_val, mt r.inj n.symm]

theorem ev_smul (c : C) (A : Finset κ → C) (t) : G.ev (c • A) t = c * G.ev A t := by simp [G.ev, Finset.mul_sum, mul_assoc]

theorem Shows.shows {A} (h : E.Shows (up L) χ w x A) (f : E.Fld (up L)) :
    (U.lines E.Q).Shows L (fun i => .inr ⟨_, h.mem i⟩) (E.F χ L 1) (fun b => blk _ (x b)) A :=
  ⟨h.toReps.represents U, fun b => (h.lead b).imp fun _ k => ⟨k.1, fun t => (k.2.F U f h.toReps t).trans (ev_smul ..)⟩⟩

theorem Shows.top {A N} (h : E.Shows Z.K χ w x A) (f : E.Fld N) :
    (U.lines E.Q).Shows ⊤ (fun i => .inr ⟨_, h.mem i⟩) (E.F χ ⊤ 1) (fun b => blk _ (x b)) A :=
  Shows.shows U (by rwa [up_top]) (by rw [up_top]; exact f.mono f.le (Z.admissibleMono f.ok f.le .refl))

theorem Rows.cov {r} {ρ : Fin r → Z.B.X} (h : Rows (up L) ρ x) : ∀ a, blk E.Q (x true) a ≠ blk _ (x false) a → ∃ i, a ∈ orb L (.inl (ρ i)) := by
  simpa [Rows] using h

theorem Sees.ne {N} (s : E.Sees N χ x) (f : E.Fld N) (b) : E.form N χ 1 0 (x b) ≠ 0 := by
  obtain ⟨_, -, -, -, _, _, _, _, _, _, -, w, _, _, _, A, -, -, -, -, h, seen⟩ := s.seen
  obtain ⟨c, n, l⟩ := h.lead b
  rw [l.form f h.toReps (t := 0) fun _ _ _ => rfl]
  simpa [G.ev, zero_pow_eq, n] using seen.A_ne b

theorem Sees.visible (s : E.Sees (up N) χ x) (f : E.Fld (up N)) (t : (U.ext E.Q).Tower N ⊤ 1 (E.F χ)) (e : up L = Z.Kω) (le : N ≤ L) :
    (U.lines E.Q).Visible N L (E.F χ ⊤ 1) (E.F χ N 1) := by
  obtain ⟨r, ρ, cov, meet, _, _, _, _, _, _, wω, w, π, πω, a, A, rω, hπ, hω, hK, hN, seen⟩ := s.seen
  rw [← e] at rω hω
  refine Lines.visible seen (StableLifts.form t le_top .refl) t.galois le (x := fun b => blk _ (x b)) (fun b => inv_blk ((s.inv b).mono up_le)) ?_
    (hK.top U f) (hN.shows U f) (rω.represents U) (fun j => orb_line.2 (by rw [up_top]; exact hπ j)) (fun j => orb_line.2 (hω j))
    (fun i => .inl (ρ i)) (Rows.cov (by rwa [up_top])) ?_
  · rintro (r | z) <;> simp [NonvanishingEigenfunction.lines]
  · rintro (s | z) n
    exacts [(meet s).imp fun i m => inl_mem_orbit_inl_iff.2 (by rwa [up_top]), (n ⟨z, rfl⟩).elim]

theorem Aux.aux (a : E.Aux (up N) (up M)) (e : up L = Z.Kω) : (U.lines E.Q).Aux p N M L := by
  refine ⟨hp.1, normal_up a.galoisM, up_mono.1 a.le, up_mono.1 (a.leω.trans e.ge), reach_two ?_, ?_, ?_, index_up.symm.trans a.index, ?_⟩
  · rw [← Subgroup.relIndex_top_right, ← index_up, e, up_top]; exact Z.index_Kω
  · rw [← index_up, e]; exact Z.relIndexEqPowOfAdmissible a.ok
  · rintro _ ⟨z, rfl⟩ _ ⟨z', rfl⟩ h
    refine orb_line.2 (e ▸ a.sep _ (w_mem z.2) _ (w_mem z'.2) fun g m => ?_)
    obtain ⟨g, k, rfl⟩ := e.ge m
    exact (orb_line (z := g • z)).symm.trans ((h g k).trans orb_line)
  rintro (s | z) n g m
  swap; · exact (n ⟨z, rfl⟩).elim
  refine inl_mem_orbit_inl_iff.2 ((a.nonSplit _ (Z.place_mem s) g (mem_up.2 m)).imp fun l k => ⟨k.1, ?_⟩)
  have := (Z.smul_eq (g.1⁻¹ * l) s).2 (Place.mem_D.2 (by rw [mul_smul, k.2, inv_smul_smul]))
  rwa [mul_smul, inv_smul_eq_iff] at this

variable (E N x) in
def Lifted : Prop := (U.ext E.Q).Tower N ⊤ 1 (E.F χ) ∧
  ∃ G, (U.ext E.Q).Stable N G ∧ ∀ L, N ≤ L → Reach ⊤ L → (U.ext E.Q).Lifts L 1 .univ (E.F χ L 1) (blk _ (x true)) G

theorem Aux.ev_lifted (a : E.Aux (up N) (up M)) (h : E.Thru χ) (fl : E.Full y) (θ₀) :
    ∀ᶠ θ in zariskiBallGenericFilter p C σ, ∀ x, E.Sees (up N) (χ * tw y (θ₀ * θ)) x → ∃ U : NonvanishingEigenfunction _ _ (χ * tw y (θ₀ * θ)), E.Lifted N x U := by
  by_cases k : ∃ θ x, E.Sees (up N) (χ * tw y θ) x
  swap; · exact .of_forall fun _ _ s => (k ⟨_, _, s⟩).elim
  obtain ⟨θ, x, s⟩ := k
  obtain ⟨U⟩ := a.un h
  obtain ⟨L, e⟩ := exists_up (K := Z.K.toSubgroup) (L := Z.Kω) Z.Kω_le
  have r := reach_up.2 (a.aux U e).reach
  rw [e] at r
  have f := a.toFld
  filter_upwards [f.ev_reg a.galois h fl (s.inv true) (s.ne f _) θ₀, a.same U
    (r.trans (WreathDefect.reach_of_pow hp.1 ⟨a.le.trans a.leω, fun g m => a.galois.2 g (Z.Kω_le m)⟩ (Z.relIndexEqPowOfAdmissible a.ok) a.le a.leω)) h fl θ₀] with θ reg same x s
  replace h := h.mul (fl.toral (θ₀ * θ))
  obtain ⟨V⟩ := a.un h
  have t := f.tower V a.galois h reg (s.inv true) (s.ne f _)
  have b := a.aux V e
  exact ⟨V, t, (Lines.exists_stable t b (s.visible V f t e (b.le.trans b.leA)) (a.blocks V h) same).2 _ (inv_blk ((s.inv _).mono up_le))
    (by rw [F_one]; exact s.ne f _)⟩

theorem Lifted.pairs (l : E.Lifted N x U) (f : E.Fld (up N)) (s : E.Sees (up N) χ x) : E.Pairs (up N) χ x := by
  intro L le ok gal κ _ _ w π Δ a A r r' ρ ρ' cov cov' hπ hΔ hK hL
  obtain ⟨L, rfl⟩ := exists_up gal.1
  obtain ⟨t, G, st, l⟩ := l
  exact Lines.stablePair (B := U.ext E.Q) (x := fun b => blk _ (x b)) t (fun b => inv_blk ((s.inv b).mono up_le)) (by rw [F_one]; exact s.ne f) st l (up_mono.1 le) le_top .refl
    (reach_up.1 (Z.reach ok)) ⟨le_top, fun g _ x m => (normal_up gal).1 x m g⟩ (hK.top U f) (hL.shows U (f.mono le ok))
    (fun j => orb_line.2 (by rw [up_top]; exact hπ j)) (fun δ m => let ⟨g, k, e⟩ := hΔ δ m; ⟨⟨g, k⟩, fun j => orb_line.2 (e j)⟩)
    (fun i => .inl (ρ i)) (fun i => .inl (ρ' i)) (Rows.cov (by rwa [up_top])) cov'.cov

theorem Fld.gauss (f : E.Fld (up L)) (r : E.Reps (up L) w) (g : (U.ext E.Q).Gaussian L 1 .univ (E.F χ L 1)) : E.Gauss (up L) χ w := by
  intro ρ _ _ s φ row
  let v (j) : (U.ext E.Q).S := .inr ⟨_, r.mem j⟩
  let ψ : κ ⊕ ρ → (U.ext E.Q).X → C := Sum.elim (fun j => StableLifts.cut (B := U.ext E.Q) (orb L (v j)) 1) fun i => Sum.elim (φ i * U.u) 0
  obtain ⟨c, G₀, G, eq⟩ := exists_det g (Sum.elim v fun i => .inl (s i)) ψ (Sum.forall.2 ⟨fun j => StableLifts.one_row L (v j), fun i => U.row_blk (row i)⟩)
  refine ⟨c, G₀, fun j k => G (v j) ((U.lines _).unit L (v j)) (ψ k),
    fun s => .pi fun k => (G (.inl s)).flip (ψ k) ∘ₗ blk _ ∘ₗ DistribSMul.toLinearMap C Z.B.Pt U.u⁻¹, fun e A col l t => ?_⟩
  rw [← l.F U f r]
  convert eq (Sum.elim (fun j => t j • (U.lines _).unit L (v j)) fun i => blk _ (U.u⁻¹ • e i))
    (Sum.forall.2 ⟨fun j => (StableLifts.unit_col (U.lines _) L (v j)).smul _, fun i => U.col_blk (by simpa using col i)⟩) using 2
  · rw [Fintype.sum_sum_type, add_comm, map_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_
    · rw [Sum.elim_inl, smul_comm]; exact congrArg _ (StableLifts.one_unit (U.lines E.Q)).symm
    · ext (a | a) : 1 <;> simp [ψ, smul_smul, U.ne]
  · congr 2; ext (i | i) j <;> simp

end Site
end ArtinSoluble.L.Purity₂
