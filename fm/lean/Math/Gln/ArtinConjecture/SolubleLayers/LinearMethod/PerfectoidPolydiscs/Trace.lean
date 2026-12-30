import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Sheets
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.ProfiniteCovers.PerfectoidCover
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S]
  {f : R →ₐ[ℂ_[p]] S} {Z : Set (Pt p R)} {Z' : Set (Pt p S)}
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [TotallyDisconnectedSpace Γ] {ρ : Γ →* S →ₐ[ℂ_[p]] S}
variable {ι X I : Type} [Fintype ι] [Fintype I] {D : Disc p ι X}
set_option maxHeartbeats 1000000 in
theorem IsCover.exact_sum {f : Hol D →ₐ[ℂ_[p]] S} {Z : Set (Pt p (Hol D))} (h : IsCover ρ f Z' Z) (hZ : OpenIn Z (spec D))
    {Γ₀ : Subgroup Γ} [Γ₀.Normal] (ho : IsOpen (Γ₀ : Set Γ)) (hc : IsCompact (Γ₀ : Set Γ)) {k : ℤ} (deep : Deep Z' k)
    {r : ℝ} (hr : 0 < r) {U : I → Set (Pt p S)} (hU : ∀ i, IsSheet ρ Γ₀ Z' (U i)) {ψ : I → AlexanderSpanierDeRhamCochain p S} {φ : I → AlexanderSpanierDeRhamCochain p (Hol D)}
    (hd : ∀ i, Descends (small r) (small r) f Z' (U i) (spec D) k (ψ i) (φ i)) (h0 : (small r).Exact Z' k (∑ i, ψ i)) :
    (small ((p : ℝ) ^ (k.toNat + 3) * r)).Exact (spec D) k (∑ i, φ i) := by
  have sf := isSoft_small (p := p) (R := S) hr.le
  have sb := isSoft_small (p := p) (R := Hol D) hr.le
  have cl : (small r).Closed (spec D) k (∑ i, φ i) := Finset.sum_induction _ _ (fun _ _ => .add) .zero fun i _ => (hd i).base
  rcases lt_or_ge k 0 with l | l
  · rw [show ∑ i, φ i = 0 from (sb.deg_neg k l).le cl.deg]; exact .zero
  lift k to ℕ using l
  have sub {T : Type} [TopologicalSpace T] {U V : Set T} : OpenIn U V → U ⊆ V := fun ⟨_, _, e⟩ => e ▸ Set.inter_subset_left
  have p1 : (1 : ℝ) ≤ p := mod_cast (Fact.out : p.Prime).pos
  have mono (n : ℕ) {x} {a : AlexanderSpanierDeRhamCochain p (Hol D)} : a ∈ (small r).null x → a ∈ (small (p ^ n * r)).null x := AlexanderSpanierCochain₃.loc_mono fun ω m =>
    let ⟨_, _, l, e⟩ := Calc.le_of_small hr.le m.2
    ⟨m.1, Calc.small_of_le e fun z => (l z).trans_le (le_mul_of_one_le_left hr.le (one_le_pow₀ p1))⟩
  have out : (small r).NullOn (spec D \ Z) (∑ i, φ i) := fun x m => sum_mem fun i _ =>
    (hd i).base_null x ⟨m.1, fun ⟨y, k, e⟩ => m.2 (e ▸ h.maps (sub (hU i).1 k))⟩
  choose z cz z1 z0 using fun i => sf.exists_extend (hU i).1 (SoftComplexes.chain_sub (sf.chain_open (hU i).1 (hd i).top.1 (hd i).top_null) (sf.closed (hd i).eq).1)
  simp only [sub_sub_cancel] at z1
  have ex := h0.sub (Finset.sum_induction (s := .univ) (fun i => ψ i - z i) _ (fun _ _ => .add) .zero fun i _ => sf.exact_extend (hU i).1
    (SoftComplexes.exact_congr (hd i).eq (sub_mem (hd i).top.deg (cz i).1) fun x m => SoftComplexes.meq (neg_mem (z1 i x m)))
    fun x m => sub_mem ((hd i).top_null x m) (z0 i x m))
  rw [Finset.sum_sub_distrib, sub_sub_cancel] at ex
  obtain ⟨_, _, hX, hW⟩ := Tr.exists_actions h
  have := Tr.locCpt h.top
  have := Tr.locCpt h.base
  have := Tr.proper h hX
  have B := Tr.res_bij h.top hr.le
  have B' {j a} (e : (small r).Exact Z' j a) := ((B j).exact a (sf.closed e)).2 e
  have key := (Tr.base h hX hW hr).exact ho hc (k := k) (Tr.parts h hX hW hr (fun _ m => Tr.isPerf_spec (sub hZ m)) Γ₀)
    (fun j l b c => let ⟨a, c, e⟩ := (B j).surj b c; by simpa only [sub_add_cancel] using e.add (B' (deep r hr j l a c)))
    (U := fun i => Subtype.val ⁻¹' U i) (fun i γ x m => by rw [Set.mem_preimage, hX, inv_inv]; exact (hU i).2 γ x m)
    (z := fun i => Tr.res Z' (z i)) (φ := fun i => Tr.res Z (φ i)) (fun i => Tr.res_deg (hd i).base.deg)
    (fun i y => Tr.res_reg ((hd i).base.reg y (sub hZ y.2)))
    (fun i y n => Tr.res_null (mono 3 ((hd i).base_null y ⟨sub hZ y.2, fun ⟨x, m, e⟩ => n ⟨⟨x, sub (hU i).1 m⟩, m, Subtype.ext e⟩⟩)))
    (fun i x m => SoftComplexes.meq (Tr.res_null (neg_mem (z1 i x m))) (by
      rw [neg_sub, AddMonoidHom.map_sub, sub_right_inj]; funext s
      rw [Tr.pull_apply, Tr.res_apply, Tr.res_apply, AlexanderSpanierDeRhamCochain.val_map, Form.body_rename, List.map_map, List.map_map]; rfl))
    (fun i x n => Tr.res_null (z0 i x ⟨x.2, n⟩)) (by rw [← map_sum (Tr.res Z')]; exact B' ex)
  have c := (SoftComplexes.chains _ _ _).nsmul_mem (sb.chain_open hZ cl.1 out) (p ^ k)
  rw [← map_sum (Tr.res Z), ← map_nsmul (Tr.res Z)] at key
  replace key := ((Tr.res_bij h.base (r := p ^ 3 * r) (by positivity) k).exact _ ⟨⟨c.1, c.2, c.3.imp fun _ h => ⟨h.1, h.2.1, fun x m => mono 3 (h.2.2 x m)⟩⟩,
    fun x m => by rw [map_nsmul]; exact nsmul_mem (mono 3 (cl.2 x (sub hZ m))) _⟩).1 key
  have p0 : ((p ^ k : ℕ) : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
  refine (isSoft_small (by positivity)).exact_extend hZ ?_ fun x m => mono _ (out x m)
  rw [← inv_smul_smul₀ p0 (∑ i, φ i), Nat.cast_smul_eq_nsmul]
  refine key.weighted_smul (inv_ne_zero p0) fun _ _ => ⟨by positivity, ?_⟩
  rw [norm_inv, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
  simp [pow_add, mul_assoc]
end ArtinSoluble.L.BerkovichSpaces
