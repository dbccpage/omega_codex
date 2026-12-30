import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.Chains.ShortOrbit
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.LevelGraphProperties

namespace AbsoluteGrothendieck.LeglessGraphSystems.LeglessChains
open AbsoluteGrothendieck.VertexKernelTriviality AbsoluteGrothendieck.LeglessGraphSystems.FixedLifts
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F] {S : Sys F 0} {a : Act S} {g : ℕ}

omit [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] [Fact p.Prime] in
theorem ch0_orb (hX : ∀ M : OpenSubgroup F, (S.X M).IsAdmissibleLevelGraph p (nil F) g) (ok : a.Ok) {A M : OpenSubgroup F} (hA : Nle M A)
    {e : a.E} (h : PreservesSubgroup (a.κ e) M) {v v0 : (S.X M).V} (hv : ∃ m ∈ A, a.ev M e v = (S.X M).av m v)
    (hc : a.JoinedByInvariantDarts M A e v v0) : ∃ m ∈ A, a.ev M e v0 = (S.X M).av m v0 := by
  induction hc with
  | refl => exact hv
  | tail _ q _ =>
    obtain ⟨d, -, rfl, m, hm, q⟩ := q
    exact ⟨m, hm, by rw [(ok.gr M e h d).2, q, ((hX M).2.1 m (hA.2 hm) d).2]⟩

omit [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] [Fact p.Prime] in
theorem over_act_vertex_of_mem (hS : S.Cmp p (nil F) g) {A M : OpenSubgroup F} (hM : Nle M A) {v : (S.X M).V} {u : (S.X A).V}
    (h : S.ov M A v u) {m : F} (hm : m ∈ A) : S.ov M A ((S.X M).av m v) u := by
  have := (hS.2.1 M A hM).2.2.1 m ⟨hM.2 hm, le_normaliser_self _ hm⟩ v u h
  rwa [(S.X A).vertexAction_trivial m hm] at this

omit [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] in
theorem preserves_inclusion_mul_pow (ok : a.Ok) {σ : a.E} {B U : OpenSubgroup F} {y : F} (i : ℕ) (h1 : Nle U B) (h2 : PreservesSubgroup (a.κ σ) U)
    (hy : y ∈ B) : PreservesSubgroup (a.κ (a.ι y * σ ^ i)) U := operator_mul_preserves (inner_operator_preserves_of_mem_normalizer ok (h1.2 hy)) (operator_pow_preserves h2 i)

def Dat (a : Act S) (l : ℕ) (A M : OpenSubgroup F) (γ : a.E) (w : (S.X A).V) (q : ℕ) (D : Subgroup F) : Prop :=
  ∃ (b : ℕ) (v : (S.X M).V), (M : Subgroup F).relIndex A = l ^ b ∧ S.ov M A v w ∧ a.ev M (γ ^ l ^ b) v = v ∧
    D = Cv a A M ((γ ^ l ^ b) ^ q) v

variable {l : ℕ} [Fact l.Prime] {σ : a.E} {B N A : OpenSubgroup F} {e : ℕ}

theorem ch0_dat (hPE : PrimeToLPowerHasPPowerOrder p) (hLi : LeglessGraphSystems.Lift_Cut p) (hl : l ≠ p) (hS : S.Cmp p (nil F) g) (ok : a.Ok)
    (hsm : a.Small p σ) (hCy : DartStabiliserCyclic S) (hs : InvariantOpenTriple p (a.κ σ) B N A) (he : ¬ p ^ (e + 1) ∣ l - 1) {M : OpenSubgroup F}
    (hM : IsInvariantNormalWithLGroupQuotient l (a.κ σ) B A M) {y : F} (hy : y ∈ B) (i : ℕ) {w : (S.X A).V} (hw : a.ev A (a.ι y * σ ^ i) w = w) :
    ∃ D : Subgroup F, Dat a l A M (a.ι y * σ ^ i) w (p ^ e) D := by
  obtain ⟨b, hb⟩ := hM.1.2.2
  have hA : Nle M A := normalIn_of_le_of_le hM.1.1 hM.1.2.1 hs.aB.1
  have k1 := preserves_inclusion_mul_pow ok i hM.1.1 hM.2 hy
  have k2 := preserves_inclusion_mul_pow ok i hs.aB hs.kA hy
  obtain ⟨-, j, hj⟩ := hPE l F S a σ B A M y i b ok hsm hs.kB hs.kA hs.aB hs.pp hM hy (dvd_of_eq hb)
  obtain ⟨v, hv⟩ := (hS.2.1 M A hA).2.1 w
  have h3 := ok.ov M A _ hA k1 k2 v _ hv
  rw [hw] at h3
  obtain ⟨u, hu, h4⟩ := (hS.2.1 M A hA).2.2.2.1 v _ _ hv h3
  obtain ⟨m, hm, hf⟩ := (hLi l F g S a A M _ (l ^ b) j e hl (hS.1 M) ok hCy hA hM.1.2.2 k2 k1
    (trivialOperator_mono hj hs.aB.1) he).1 v ⟨u, hu, h4.symm⟩
  exact ⟨_, b, _, hb, over_act_vertex_of_mem hS hA hv hm, hf, rfl⟩

theorem ch0_back (hPE : PrimeToLPowerHasPPowerOrder p) (hLi : LeglessGraphSystems.Lift_Cut p) (hl : l ≠ p) (hS : S.Cmp p (nil F) g) (ok : a.Ok)
    (hsm : a.Small p σ) (hCy : DartStabiliserCyclic S) (hR : a.Ret p) (hs : InvariantOpenTriple p (a.κ σ) B N A) (he : ¬ p ^ (e + 1) ∣ l - 1)
    {M1 : OpenSubgroup F} (n1 : IsInvariantNormalWithLGroupQuotient l (a.κ σ) B A M1) {y : F} (hy : y ∈ B) (i : ℕ) {x : F}
    (x4 : ∀ f ∈ B, f * x * f⁻¹ * x⁻¹ ∈ M1) {v : (S.X M1).V}
    (hv1 : ∃ m ∈ A, a.ev M1 (a.ι y * σ ^ i) v = (S.X M1).av m v)
    (hx : ∀ w : (S.X A).V, a.ev A (a.ι y * σ ^ i) w = w → ∃ (M : OpenSubgroup F) (D : Subgroup F),
      IsInvariantNormalWithLGroupQuotient l (a.κ σ) B A M ∧ M ≤ M1 ∧ x ∈ D ⊔ (M1 : Subgroup F) ∧ Dat a l A M (a.ι y * σ ^ i) w (p ^ e) D) :
    x ∈ (S.X M1).K v := by
  have hA1 : Nle M1 A := normalIn_of_le_of_le n1.1.1 n1.1.2.1 hs.aB.1
  have k1 := preserves_inclusion_mul_pow ok i n1.1.1 n1.2 hy
  have k2 := preserves_inclusion_mul_pow ok i hs.aB hs.kA hy
  obtain ⟨b0, hb0⟩ := n1.1.2.2
  obtain ⟨⟨j, m, hm, hj⟩, -⟩ := hPE l F S a σ B A M1 y i b0 ok hsm hs.kB hs.kA hs.aB hs.pp n1 hy (dvd_of_eq hb0)
  obtain ⟨v0, w, hw, hch⟩ := hR M1 A _ v hA1 k1 k2 ⟨j, fun d => ⟨m, hm, by
    have h := ok.dartAction_mul M1 _ _ (inner_operator_preserves_of_mem_normalizer ok (hA1.2 hm)) hj.1 d
    rwa [mul_inv_cancel_left, hj.2.2.1 d, ok.dartAction_inner M1 m (hA1.2 hm)] at h⟩⟩ hv1
  obtain ⟨m0, hm0, h5⟩ := ch0_orb hS.1 ok hA1 k1 hv1 hch
  have h6 := ok.ov M1 A _ hA1 k1 k2 v0 w hw
  rw [h5] at h6
  obtain ⟨M, D, hM, hle, hx, b, vM, q1, q2, q3, rfl⟩ := hx w ((hS.2.1 M1 A hA1).1 _ _ _ h6 (over_act_vertex_of_mem hS hA1 hw hm0))
  have hMA : Nle M A := normalIn_of_le_of_le hM.1.1 hM.1.2.1 hs.aB.1
  have hMM : Nle M M1 := normalIn_of_le_of_le hM.1.1 hle n1.1.1.1
  obtain ⟨v1, r1, r2⟩ := (hS.2.2.1 M M1 A hMM hA1 hMA vM w).1 q2
  have k4 := operator_pow_preserves k1 (l ^ b)
  rw [kernelCommutator_sup_eq_of_over hS hMM hMA hA1 (operator_pow_preserves k4 _) r1] at hx
  have r3 := operator_fixes_vertex_below hS ok hMM (operator_pow_preserves (preserves_inclusion_mul_pow ok i hM.1.1 hM.2 hy) _) k4 r1 q3
  obtain ⟨m1, hm1, rfl⟩ := (hS.2.1 M1 A hA1).2.2.2.1 v0 v1 w hw r2
  obtain ⟨-, j2, hj2⟩ := hPE l F S a σ B A M1 y i b ok hsm hs.kB hs.kA hs.aB hs.pp n1 hy (by
    rw [← q1]; exact Subgroup.relIndex_dvd_of_le_left _ hle)
  obtain ⟨m', hm', s1, s2⟩ := (hLi l F g S a A M1 _ (l ^ b) j2 e hl (hS.1 M1) ok hCy hA1 n1.1.2.2 k2 k1
    (trivialOperator_mono hj2 hs.aB.1) he).2 v0 v hch m1 hm1 r3
  rw [s2] at hx
  have hx2 := (kernelCommutator_le_vertexKernel_inf (hS.1 M1) ok hA1.1 (operator_pow_preserves k4 _) (operator_pow_preserves (operator_pow_preserves k2 _) _)
    (vertexOperator_pow_fixed ok k4 s1 _) hx).1
  have hx3 := ((hS.1 M1).2.2.2.2.2.1 _).2.2.2 m'⁻¹ (Subgroup.inv_mem _ (hA1.2 hm')) x hx2
  rw [CommonVertexKernel.vertexAction_inv_vertexAction _ (hA1.2 hm')] at hx3
  have hx4 := ((hS.1 M1).2.2.2.2.2.1 v).1 (x4 m'⁻¹ (B.toSubgroup.inv_mem (hs.aB.1 hm')))
  have hx5 := Subgroup.mul_mem _ (Subgroup.inv_mem _ hx4) hx3
  rwa [show (m'⁻¹ * x * m'⁻¹⁻¹ * x⁻¹)⁻¹ * (m'⁻¹ * x * m'⁻¹⁻¹) = x by group] at hx5

end
end AbsoluteGrothendieck.LeglessGraphSystems.LeglessChains
