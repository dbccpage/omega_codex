import Gln.ArtinConjecture.AllFields.GaloisPoints.TangentDimension.Global
import Gln.ArtinConjecture.AllFields.GaloisPoints.Presentation
import Gln.ArtinConjecture.AllFields.GaloisPoints.JacobianCriterion
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module ArtinAllFields.Gal.Count
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S T : F.Lev} {z : Point (Y n b S)} {J : Finset F.Prime} {v : F.Prime}

variable (ok : Ok n b S)
include ok

theorem exists_locCoords (hp : (p : Y n b S) ∈ z.ker) (hv : Wild v) (hd : z.pt.Distinct v) :
    ∃ s : Finset (Dec v × Fin (n + 1) × Fin (n + 1)), 2 * s.card ≤ (v.place.locDeg F.G + 1) * ((n + 1) * (n + 2)) ∧
      ∀ h, IsLocTan z v h → (∀ a ∈ s, h a.1 a.2.1 a.2.2 = 0) → h = 0 := by
  obtain ⟨_, le⟩ := Cut.finrank_le ((Cut.comap (totalDimensionDrop_zero (P := fun _ => True) hp hv (basis ok hv) hd) (locTan z v).subtype).imp le_rfl
    fun x i _ => Subtype.ext (i ⟨trivial, x.2⟩))
  obtain ⟨s, c, H⟩ := Count.exists_coords fun a : Dec v × Fin (n + 1) × Fin (n + 1) => ev z v a.1 a.2.1 a.2.2 ∘ₗ (locTan z v).subtype
  refine ⟨s, by rw [← two_β]; zify at c ⊢; linarith, fun h t e => ?_⟩
  ext g i l; exact H ⟨h, t⟩ e (g, i, l)

theorem IsFree.exists_der (h : IsFree J z) (hd : ∀ v, Wild v → z.pt.Distinct v) (a : ∀ v : F.Prime, Dec v → Mat n z.k)
    (ha : ∀ v, Wild v → IsLocTan z v (a v)) (X : F.Prime → Mat n z.k) (η : F.Prime → Fin (n + 1) → z.k) :
    ∃ d ∈ Der z.f (ts n b S),
      (∀ v, Wild v → ∃ m ∈ tri n z.k (up v), ∀ g : Dec v, ((upt n b S).loc v g).y.map d = a v g + algebraCommutator z.pt.t m (z.pt.loc v g).y) ∧
      ∀ w ∈ J, ¬ Wild w → d ∘ (upt n b S).η w = η w ∧
        ∃ m, ((upt n b S).x (frob w)).y.map d = X w + algebraCommutator z.pt.t m (z.pt.x (frob w)).y := by
  have hp := h.p_mem
  by_contra no
  let π := (Der z.f (ts n b S)).subtype ∘ₗ LinearMap.fst z.k _ z.k
  let c := LinearMap.snd z.k (Der z.f (ts n b S)) z.k ∘ₗ LinearMap.fst z.k _ (Mat n z.k)
  have := finite_Der hp (ts n b S)
  have le := count h π (·.1.2) (fun v x => (Wild v → dev z v (x.1.1, x.2) = x.1.2 • a v) ∧
    (¬ Wild v → tameTangentMap z v (x.1.1, x.2) = x.1.2 • (η v, X v))) (fun _ => 0) (fun v _ => ?_) ?_
  · have := (ok.isCut.le_tangentDim bot_le hp).trans ((tangentDim_le_union_ts_add hp _).trans (Nat.add_le_add_right (Point.tangentDim_anti hp Set.subset_union_right) _))
    rw [finrank_prod, finrank_self, Finset.sum_const_zero] at le
    rw [Point.tangentDim] at this; omega
  · by_cases hv : Wild v
    · refine (Cut.comap (totalDimensionDrop_zero (P := fun _ => True) hp hv (basis ok hv) (hd v hv)) (dev z v ∘ₗ π.prodMap .id - c.smulRight (a v))).imp
        (by simp [full, hv]) fun x i m => ⟨fun _ => sub_eq_zero.1 (i ⟨trivial, ?_⟩), absurd hv⟩
      rw [lie, if_pos hv] at m
      exact (locTan z v).sub_mem (isLocTan_dev_of_mem_der hv m hp x.1.1.2) ((locTan z v).smul_mem _ (ha v hv))
    · exact cut_lin (tameTangentMap z v ∘ₗ π.prodMap .id - c.smulRight (η v, X v)) (by rw [full_tame z hv, sub_zero]) fun x _ e =>
        ⟨hv.elim, fun _ => sub_eq_zero.1 e⟩
  rintro ⟨d, r⟩ m hm q
  dsimp only at q
  rcases eq_or_ne r 0 with rfl | r0
  · refine ⟨fun v e => ?_, fun e => Prod.ext (Subtype.ext e) rfl⟩
    simp only [zero_smul] at q
    by_cases hv : Wild v
    · exact ⟨(q v e).1 hv, absurd hv⟩
    · exact kills_deep hp (deep_of_mem ok h (e.resolve_left hv) hv) d.2 ((q v e).2 hv)
  simp only [← inv_smul_eq_iff₀ r0, ← map_smul] at q
  refine (no ⟨r⁻¹ • d.1, Submodule.smul_mem _ _ d.2, fun v hv => ⟨r⁻¹ • m v, Submodule.smul_mem _ _ (hm v hv), fun g =>
    eq_add_of_sub_eq (congrFun ((q v (.inl hv)).1 hv) g)⟩, fun w e hw => ⟨congrArg Prod.fst ((q w (.inr e)).2 hw), r⁻¹ • m w, ?_⟩⟩).elim
  rw [← loc_tame (ufl n b S) hw, ← loc_tame (fl z) hw]
  exact eq_add_of_sub_eq (congrArg Prod.snd ((q w (.inr e)).2 hw))

variable (h : IsFree ∅ z)
include h
theorem IsFree.tangentDim_le (hd : ∀ v, Wild v → z.pt.Distinct v) : z.tangentDim (ts n b S) ≤ expectedDimension n S := by
  simpa using sum_loss (s := ∅) h 0 fun v m => have hv : Wild v := m.resolve_right (by simp); loss_zero h.p_mem hv (basis ok hv) (hd v hv)
theorem IsFree.general (hz : expectedDimension n S < z.dim + 20) (hv : Wild v) : z.pt.Indep v ∧ z.pt.Distinct v ∧ z.pt.SpansAt v := by
  have no : ¬ Loss z v z.ker (v.place.locDeg F.G - β n) := fun a => by
    have := a.one ok h (.inl hv); have := Count.dim_le h.p_mem; have := deg_big ok hv; omega
  have i := not_imp_comm.1 (loss_dep h.p_mem hv (basis ok hv)) no
  exact ⟨i, indep_distinct hv i, not_imp_comm.1 (loss_span h.p_mem hv (basis ok hv)) no⟩

theorem IsFree.root (α : Root F n) (hα : (upt n b S).rootIdeal α ≤ z.ker) (hz : expectedDimension n S < z.dim + α.v.place.locDeg F.G + 20) :
    z.tangentDim ((upt n b S).rootIdeal α ∪ ts n b S) + (α.v.place.locDeg F.G + 1) ≤ expectedDimension n S ∧
    z.pt.OnlyRel α.v α.i α.k ∧ (∀ v, Wild v → v ≠ α.v → z.pt.Indep v) ∧
    ∃ g ∈ Dec α.v, F.ε g = 1 ∧ (z.pt.loc α.v g).y α.i α.k ≠ 0 := by
  have hp := h.p_mem
  have B := basis ok α.wild
  have := Count.dim_le hp
  have no : ¬ Loss z α.v z.ker (α.v.place.locDeg F.G + 1 + (α.v.place.locDeg F.G - β n)) := fun a => by
    have := a.one ok h (.inl α.wild); have := deg_big ok α.wild; omega
  have o := not_imp_comm.1 (loss_root_dep hp hα B) no
  have i (v) (hv : Wild v) (ne : v ≠ α.v) : z.pt.Indep v := by_contra fun c => by
    have := (loss_dep hp hv (basis ok hv) c).two ok h (.inl hv) (loss_root_ker ok h hα) (.inl α.wild) ne
    have := deg_big ok hv; omega
  refine ⟨?_, o, i, by by_contra! c; exact no (loss_root_entry hp hα B c)⟩
  have le := sum_loss (s := (upt n b S).rootIdeal α) h (fun v => if v = α.v then α.v.place.locDeg F.G + 1 else 0) fun v m => by
    have hv : Wild v := by simpa using m
    split_ifs with e
    · subst e; exact loss_root hp hα B o
    · exact loss_zero hp hv (basis ok hv) (indep_distinct hv (i v hv e))
  rw [Finset.sum_ite_eq', if_pos (by simp [mem_wildLev, α.wild])] at le
  omega

theorem IsFree.thin (h0 : I0 n b S ≤ z.ker) {r : ℕ} (hr : r ≤ (n + 1) * (n + 2) + 1)
    (H : ∀ v : F.Prime, Wild v → ∃ (B : LocBasis v) (s : Finset _), s.card = r ∧ ∀ i ∈ s, (z.pt.x (B.g i)).y = 1) :
    2 * z.dim + (wildLev F).primes.card * r * ((n + 1) * (n + 2)) ≤ 2 * expectedDimension n S := by
  rw [← two_β] at hr ⊢
  have le := sum_loss (s := z.ker) h (fun _ => r * β n) fun v m => by
    have hv : Wild v := by simpa using m
    obtain ⟨B, s, rfl, e⟩ := H v hv
    have : 1 ≤ β n := by have := card_roots n true; omega
    exact loss_thin h.p_mem hv B s e (by nlinarith [deg_sq ok hv])
  rw [Count.dim_eq h0, Finset.union_empty, Finset.sum_const, nsmul_eq_mul] at le
  zify; linarith

end ArtinAllFields.Gal
