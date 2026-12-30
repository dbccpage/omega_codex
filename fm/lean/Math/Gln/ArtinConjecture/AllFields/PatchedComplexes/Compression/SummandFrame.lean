import Gln.ArtinConjecture.AllFields.PatchedComplexes.Compression.PolarMaps
import Gln.ArtinConjecture.AllFields.RigidSpaces.RieszProjector
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules
open CategoryTheory IsLocalRing Compression₂
variable {A : Type} [CommRing A] {E X Y T : Cx A}

theorem Compression₂.weakKer {f : X ⟶ Y} {g : Y ⟶ T} (sp : IsSplit f g) : OperatorCalculus.WeakKer f g := by
  choose r s a b c using sp.2
  let σ (n : ℤ) : ((ShortComplex.mk f g sp.1).map (HomologicalComplex.eval _ _ n)).Splitting := ⟨r n, s n, a n, b n, c n⟩
  exact OperatorCalculus.weakKer_of_dist (δ := (CochainComplex.trianglehOfDegreewiseSplit _ σ).mor₃)
    ((HomotopyCategory.distinguished_iff_iso_trianglehOfDegreewiseSplit _).2 ⟨_, σ, ⟨Iso.refl _⟩⟩)

variable [IsLocalRing A] [IsNoetherianRing A]

theorem IsSplit.tri [∀ i, IsAdicComplete (maximalIdeal A) (X.X i)] [∀ i, IsAdicComplete (maximalIdeal A) (Y.X i)]
    [∀ i, IsAdicComplete (maximalIdeal A) (T.X i)] {f : X ⟶ Y} {g : Y ⟶ T} (sp : IsSplit f g) {x y z} (mX : OperatorCalculus.Model (maximalIdeal A) x)
    (mY : OperatorCalculus.Model (maximalIdeal A) y) (mT : OperatorCalculus.Model (maximalIdeal A) z) (cf : x ≫ f = f ≫ y) (cg : y ≫ g = g ≫ z) (𝔟 : Ideal A) :
    IsTri 𝔟 (mX.ι ≫ f ≫ mY.π) (mY.ι ≫ g ≫ mT.π) := by
  obtain ⟨r, s, rf, gs, fr, gf⟩ := split sp
  have πf := htpy (mX.π_natural mY ⟨.ofEq cf⟩)
  have πg := htpy (mY.π_natural mT ⟨.ofEq cg⟩)
  have ιg := htpy (mY.ι_natural mT ⟨.ofEq cg⟩)
  have back {i v} (h : f.f i v ∈ cyc Y 𝔟 i) : v ∈ cyc X 𝔟 i := (mem_cyc_iff rfl).2 (by
    ent small_map (r _) ((mem_cyc_iff rfl).1 h) with [← hom_dif, rf])
  refine ⟨fun i v hv => ⟨fun h => ?_, fun ⟨w, hw, h⟩ => ?_⟩, fun i inj v hv => ?_⟩
  · have : g.f i (mY.ι.f i v) ∈ boundary₂ T 𝔟 i := by ent add_mem (hom_apply_mem_boundaries₃ mT.ι h) (map_cyc (ιg 𝔟 i) hv)
    obtain ⟨t, ht⟩ := (mem_boundaries_iff_sub_mem_smul_top (sub_add_cancel i 1)).1 this
    obtain ⟨w, hw⟩ : ∃ w, mY.ι.f i v - f.f i w ∈ boundary₂ Y 𝔟 i := ⟨r i (mY.ι.f i v - dif Y _ _ (s _ t)),
      (mem_boundaries_iff_sub_mem_smul_top (sub_add_cancel i 1)).2 ⟨s _ t, by ent small_map (s i) ht with [fr, hom_dif, gs]⟩⟩
    have c : w ∈ cyc X 𝔟 i := back (by ent sub_mem (hom_cyc mY.ι hv) (boundaries_le_cycles₃ hw))
    exact ⟨_, hom_cyc mX.π c, by ent add_mem (hom_apply_mem_boundaries₃ mY.π hw) (map_cyc (πf 𝔟 i) c) with [π_ι]⟩
  · ent sub_mem (hom_apply_mem_boundaries₃ (mY.ι ≫ g ≫ mT.π) h) (map_cyc (πg 𝔟 i) (hom_cyc (mX.ι ≫ f) hw)) with [gf]
  have near (k : ℕ) (𝔠 : Ideal A) (le : 𝔟 ≤ 𝔠) (op : maximalIdeal A ^ k ≤ 𝔠) : ∃ w ∈ cyc mY.P 𝔠 i, v - (mY.ι ≫ g ≫ mT.π).f i w ∈ boundary₂ mT.P 𝔠 i := by
    obtain ⟨x', y', z', cf, cg, ⟨_, -, -, ae, -⟩, b, ab, -⟩ : ∃ x' y' z', x' ≫ f = f ≫ y' ∧ y' ≫ g = g ≫ z' ∧
        Fit 𝔠 (i + 1) (mX.π ≫ mX.ι) x' ∧ Fit 𝔠 i (mT.π ≫ mT.ι) z' := by
      obtain ⟨n, h⟩ := ((eventually_fit_pow mX isUnit_one op (i + 1)).and (eventually_fit_pow mT isUnit_one op i)).exists
      rw [one_smul, one_smul] at h
      exact ⟨_, _, _, comm_pow cf n, comm_pow cg n, h⟩
    have cf (i v) : f.f i (x'.f i v) = y'.f i (f.f i v) := congr($(cf).f i v)
    have cg (i v) : g.f i (y'.f i v) = z'.f i (g.f i v) := congr($(cg).f i v)
    obtain ⟨w, a, gw, dw⟩ : ∃ w a, g.f i w = b.f i (mT.ι.f i v) ∧ f.f (i + 1) a - dif Y i _ w ∈ 𝔟 • (⊤ : Submodule A (Y.X (i + 1))) :=
      ⟨_, r _ (dif Y i _ (s i (b.f i (mT.ι.f i v)))), gs _ _, by
        ent neg_mem (small_map (s _) ((mem_cyc_iff rfl).1 (hom_cyc (mT.ι ≫ b) hv))) with [fr, hom_dif, gs]⟩
    have fa := (mem_boundaries_iff_sub_mem_smul_top rfl).2 ⟨w, dw⟩
    have ca := back (boundaries_le_cycles₃ fa)
    have := inj _ (hom_cyc mX.π ca) (by ent sub_mem (hom_apply_mem_boundaries₃ mY.π fa) (map_cyc (πf 𝔟 _) ca))
    have : x'.f _ a ∈ boundary₂ X 𝔠 (i + 1) := by ent sub_mem (bdy_le_bdy_of_le le (hom_apply_mem_boundaries₃ (mX.ι ≫ x') this)) (map_cyc ae (cyc_mono le ca))
    obtain ⟨t, ht⟩ := (mem_boundaries_iff_sub_mem_smul_top rfl).1 this
    have c : y'.f i w - f.f i t ∈ cyc Y 𝔠 i := (mem_cyc_iff rfl).2 (by
      ent sub_mem (small_map (f.f _).hom ht) (small_map (y'.f _).hom (small_mono le dw)) with [hom_dif, cf])
    exact ⟨_, hom_cyc mY.π c, by
      ent sub_mem (map_cyc (πg 𝔠 i) c) (hom_apply_mem_boundaries₃ mT.π (map_cyc ab (hom_cyc mT.ι (cyc_mono le hv)))) with [cg, gf, gw, π_ι]⟩
  generalize mY.ι ≫ g ≫ mT.π = g' at near ⊢
  have : (0, v) ∈ LinearMap.range ((dif mY.P i (i + 1)).prod (g'.f i).hom) ⊔ Submodule.prod (𝔟 • ⊤) (boundary₂ mT.P 𝔟 i) := by
    refine krull (𝔟 := 𝔟) (le_sup_of_le_right (Submodule.smul_le.2 fun a ha m _ => ?_)) fun k => ?_
    · exact ⟨Submodule.smul_mem_smul ha trivial, smul_mem_boundaries ha _⟩
    obtain ⟨w, a, b⟩ := near k _ le_sup_left le_sup_right
    obtain ⟨t, b⟩ := (mem_boundaries_iff_sub_mem_smul_top (sub_add_cancel i 1)).1 b
    exact ⟨_ + (0, dif mT.P _ i t), Submodule.add_mem_sup ⟨w, rfl⟩ ⟨Submodule.zero_mem _, Submodule.mem_sup_left ⟨t, rfl⟩⟩,
      mem_eq (sub_mem (small_map (LinearMap.inr A _ _) b) (small_map (LinearMap.inl A _ _) ((mem_cyc_iff rfl).1 a))) (by simp [sub_sub])⟩
  obtain ⟨_, ⟨w, rfl⟩, m, hm, e⟩ := Submodule.mem_sup.1 this
  obtain rfl := eq_sub_of_add_eq' e
  exact ⟨w, (mem_cyc_iff rfl).2 (by simpa using hm.1), hm.2⟩

theorem IsCompressionUpToNull.inter {x : X ⟶ X} {y : Y ⟶ Y} {mX : OperatorCalculus.Model (maximalIdeal A) x} {mY : OperatorCalculus.Model (maximalIdeal A) y} {𝔟 n f f' a b}
    (c : IsCompressionUpToNull mX mY 𝔟 n f f') (e : Eqv mX mY 𝔟 n f) (h : Inter 𝔟 n f a b) : Inter 𝔟 n f' (mX.ι ≫ a ≫ mX.π) (mY.ι ≫ b ≫ mY.π) :=
  ((c.comp (cp_mat_mat_comp mX mX a) (.inl e) (zero_add _)).sub ((cp_mat_mat_comp mY mY b).comp c (.inr e) (add_zero _))).null h

variable {r p : ℕ} {Φ : Frame r E X} {u : Fin (r + 1) → A} {g : ℤ} {Z : Bool → (E ⟶ E)} {dZ : Fin (r + 1) → (E ⟶ E)} {z f : Φ.FrameOperator} {b : ℤ → ℕ}

structure Compression₂.Models (z : Φ.FrameOperator) where
  E : OperatorCalculus.Model (maximalIdeal A) z.onE
  X : OperatorCalculus.Model (maximalIdeal A) z.onX
  W : OperatorCalculus.Model (maximalIdeal A) z.onW
  B : ∀ s, OperatorCalculus.Model (maximalIdeal A) (z.onB s)

namespace Compression₂.Models
variable (m : Models z)

def frame : Frame r m.E.P m.X.P where
  W := m.W.P
  B s := (m.B s).P
  incl s := (m.B s).ι ≫ Φ.incl s ≫ m.W.π
  proj := m.W.ι ≫ Φ.proj ≫ m.X.π
  aug s := cp _ _ (Φ.aug s)
  Θ := cp _ _ Φ.Θ
  i₀ := cp _ _ Φ.i₀
  capB s c := cp _ _ (Φ.capB s c)
  capW c := cp _ _ (Φ.capW c)
  capX c := cp _ _ (Φ.capX c)

def op (f : Φ.FrameOperator) : m.frame.FrameOperator := ⟨m.E.ι ≫ f.onE ≫ m.E.π, m.X.ι ≫ f.onX ≫ m.X.π, m.W.ι ≫ f.onW ≫ m.W.π, fun s => (m.B s).ι ≫ f.onB s ≫ (m.B s).π⟩

variable (h : Φ.PreLaws p u g Z dZ) (hz : z.IsZeta p u g)
include hz

theorem incl {𝔟} (s) : Eqv (m.B s) m.W 𝔟 0 (mat (Φ.incl s)) := (inter_mat (hz.incl s)).eqv _ _ (isCh_zero_mat _)
theorem proj {𝔟} : Eqv m.W m.X 𝔟 0 (mat Φ.proj) := (inter_mat hz.proj).eqv _ _ (isCh_zero_mat _)

include h

theorem aug (s) : Eqv (m.B s) m.E (ParameterIdeal u) g (Φ.aug s) :=
  let ⟨c, u, k⟩ := hz.aug s; Inter.eqv' _ _ (by rwa [one_smul]) (h.augmentation_compatibility s) isUnit_one u

theorem i₀ : Eqv m.E m.X (spanPSupIU p u) (-g - r) Φ.i₀ := let ⟨c, u, k⟩ := hz.i₀; Inter.eqv' _ _ (by rwa [one_smul]) h.iZero_isChainMap u isUnit_one
theorem capB (s c) : Eqv (m.B s) (m.B s) (spanPSupIU p u) (capDeg c) (Φ.capB s c) := (hz.capB s c).eqv _ _ (h.capB_isChainMap s c)
theorem capW (c) : Eqv m.W m.W (spanPSupIU p u) (capDeg c) (Φ.capW c) := (hz.capW c).eqv _ _ (h.capW_isChainMap c)
theorem capX (c) : Eqv m.X m.X (spanPSupIU p u) (capDeg c) (Φ.capX c) := (hz.capX c).eqv _ _ (h.capX_isChainMap c)

theorem isBdry (hf : f.IsBdry u g) : (m.op f).IsBdry u g :=
  ⟨(cp_mat_mat_comp _ _ _).inter (m.incl hz _) hf.incl, (cp_mat_mat_comp _ _ _).inter (m.proj hz) hf.proj, (m.aug h hz _).cp.inter (m.aug h hz _) hf.aug⟩

theorem preLaws (sp : IsSplit (Φ.incl false) Φ.proj) : m.frame.PreLaws p u g (fun s => m.E.ι ≫ Z s ≫ m.E.π) fun a => m.E.ι ≫ dZ a ≫ m.E.π := by
  have a := m.aug h hz
  have i := m.i₀ h hz
  have B := m.capB h hz
  have W := m.capW h hz
  have K := m.capX h hz
  refine ⟨fun s => (a s).cp.ch, (h.Theta_isChainMap.cp _ _).ch, i.cp.ch, fun s c => (B s c).cp.ch, fun c => (W c).cp.ch, fun c => (K c).cp.ch,
    fun c => ?_, fun c => ?_, fun c => ((compression_id (m.B true)).smul _).null (h.units c), ?_, fun s => ?_,
    (i.cp.comp (cp_mat_mat_comp m.E _ _) (.inl i) (zero_add _)).null h.i₀_Z, fun η e => ?_⟩
  · exact (((W c).cp.comp (cp_mat_mat_comp _ _ _) (.inl (W c)) (zero_add _)).sub
      ((cp_mat_mat_comp _ _ _).comp (B false c).cp (.inr (B _ c)) (add_zero _))).null (h.cap_incl c)
  · exact (((K c).cp.comp (cp_mat_mat_comp _ _ _) (.inl (K c)) (zero_add _)).sub
      ((cp_mat_mat_comp _ _ _).comp (W c).cp (.inr (W c)) (add_zero _))).null (h.cap_proj c)
  · obtain ⟨pt, c, n⟩ := h.point
    exact ⟨_, (c.cp m.E (m.B true)).ch, (((a true).cp.comp (c.cp m.E _) (.inl (a _)) (neg_add_cancel _)).sub (compression_id _)).null n⟩
  · exact (((h.Theta_isChainMap.cp m.W m.E).comp (cp_mat_mat_comp _ _ _) (.inr (m.incl hz s)) (zero_add _)).sub
      ((cp_mat_mat_comp _ _ _).comp (a s).cp (.inr (a s)) (add_zero _))).null (h.Θ_incl s)
  obtain ⟨k, c, n₁, n₂⟩ := h.mirror η e
  have d : -g - r + deg η = -g := by omega
  have ck := c.cp m.E m.W
  refine ⟨_, ck.ch, (((cp_mat_mat_comp _ _ _).comp ck (.inl (m.proj hz)) (add_zero _)).sub ((IsCompressionUpToNull.word K η).comp i.cp (.inr i) d)).null n₁, ?_⟩
  have := (i.cp.comp ((h.Theta_isChainMap.mono le_sup_right).cp m.W m.E) (.inl i) rfl).comp_split (k := -g - r) ck sp (m.proj hz)
    (((Eqv.word K η).comp i d).congr ((isCh_zero_mat _).comp c) n₁) (null_iff.2 fun j l e => by
      ent ((h.iZero_isChainMap.comp_null ((h.Θ_incl false).mono le_sup_right) rfl).add (h.i₀_Z.comp ((h.augmentation_compatibility false).mono le_sup_right) rfl)).entry j l
        with [Pi.add_apply, comp_sub, comp_assoc _ _ _ (zero_add g), comp_assoc _ _ _ (add_zero g)]) (by omega)
  rw [comp_assoc _ _ _ (neg_add_cancel g), comp_assoc _ _ _ (neg_add_cancel g)] at this
  rw [comp_sub] at n₂ ⊢
  exact (this.sub (i.cp.comp (IsCompressionUpToNull.sum _ fun a => (cp_mat_mat_comp m.E m.E (dZ a)).zsmul (alt (some a :: η))) (.inl i) (zero_add _))).null n₂

theorem isPolar (sp : IsSplit (Φ.incl false) Φ.proj) (pol : z.IsPolar p u g b) : (1 : m.frame.FrameOperator).IsPolar p u g b := by
  obtain ⟨ends, k, t⟩ := (polar_iff h).1 pol
  refine (polar_iff (m.preLaws h hz sp)).2 ⟨fun s => ?_, ?_⟩
  · obtain ⟨k, t⟩ := ends s
    obtain ⟨H, e⟩ := (m.B s).inv
    have a := (m.aug h hz s).mono (le_sup_right : _ ≤ spanPSupIU p u)
    have t := t.compress (fun η => (t.out η).cp m.E (m.B s)) (fun η => a.cp.comp (IsCompressionUpToNull.word (m.capB h hz s) η) (.inl a) rfl)
      fun η => .inr (a.comp (Eqv.word (m.capB h hz s) η) rfl)
    rw [← e] at t
    obtain ⟨k, t⟩ := t.after H.inv
    exact ⟨k, t.congr ⟨H.homotopyHomInvId⟩⟩
  · obtain ⟨H, e⟩ := m.W.inv
    have i := m.i₀ h hz
    rw [← hz.proj] at t
    have t := t.compress (fun η => (IsCompressionUpToNull.word (m.capX h hz) η).comp i.cp (.inr i) (by omega)) (fun η => (t.into η).cp m.W m.E)
      fun η => .inl ((Eqv.word (m.capX h hz) η).comp i (by omega))
    have c := (cp_mat_mat_comp (𝔟 := spanPSupIU p u) m.W m.X Φ.proj).comp (cp_mat_mat_comp m.W m.W z.onW) (.inl (m.proj hz)) (add_zero _)
    obtain ⟨k, t⟩ := Thru.before (φ := H.hom ≫ m.W.ι ≫ Φ.proj ≫ m.X.π) (S := fun i => words r (b i))
      ⟨t.out, t.into, fun i => by ent add_mem (t.eq i) (c.eq.entry i i) with [e, cp, comp_mat_at]⟩ H.inv
    exact ⟨k, t.congr ⟨H.homotopyInvHomId.compRight (m.W.ι ≫ Φ.proj ≫ m.X.π)⟩⟩

end Compression₂.Models
end ArtinAllFields.CyclicPatchedModules
