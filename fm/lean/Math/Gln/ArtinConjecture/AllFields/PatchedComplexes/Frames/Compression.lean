import Gln.ArtinConjecture.AllFields.PatchedComplexes.Cyclicity.Defs
import Gln.ArtinConjecture.AllFields.RigidSpaces.Summand
import Gln.ArtinConjecture.AllFields.RigidSpaces.Etale
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Compression.SummandFrame
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Compression.DerivationBaseChange
namespace ArtinAllFields.CyclicPatchedModules.Frame
open CategoryTheory IsLocalRing ArtinSoluble.CA Compression₂
variable {A R : Type} [CommRing A] [CommRing R] {r p : ℕ} {E X : Cx A} {Φ : Frame r E X} {u : Fin (r + 1) → A} {g : ℤ}
  {Z : Bool → (E ⟶ E)} {dZ : Fin (r + 1) → (E ⟶ E)} {z f : Φ.FrameOperator} {b : ℤ → ℕ} {x : A →+* R}

theorem exists_derivation {𝔟 : Ideal A} {𝔠 : Ideal R} (et : PEtale p x) (D : Derivation ℤ A (A ⧸ 𝔟)) (le : 𝔟.map x ≤ 𝔠) (hp : (p : R) ∈ 𝔠) :
    ∃ D' : Derivation ℤ R (R ⧸ 𝔠), ∀ a b, D a = Ideal.Quotient.mk 𝔟 b → D' (x a) = Ideal.Quotient.mk 𝔠 (x b) := by
  let _ := x.toAlgebra
  have z : Ideal.span {(p : R)} • (⊤ : Submodule R (R ⧸ 𝔠)) = ⊥ := by
    rwa [← Submodule.le_annihilator_iff, Submodule.annihilator_top, Ideal.annihilator_quotient, Ideal.span_singleton_le_iff_mem]
  have : IsAdicComplete (Ideal.span {(p : R)}) (R ⧸ 𝔠) :=
    { haus' := fun y h => by simpa only [pow_one, z, SModEq.bot] using h 1
      prec' := fun f h => ⟨f 1, fun n => (le_total n 1).elim h fun l => by
        rw [show f 1 = f n by simpa only [pow_one, z, SModEq.bot] using h l]⟩ }
  obtain ⟨D', h, -⟩ := PEtale.derivation (A := A) (B := R) et
    ((Ideal.quotientMapₐ 𝔠 (Algebra.ofId A R) (Ideal.map_le_iff_le_comap.1 le)).toLinearMap.compDer D)
  exact ⟨D', fun a b e => (h a).trans (congrArg (Ideal.quotientMap 𝔠 x (Ideal.map_le_iff_le_comap.1 le)) e)⟩

namespace Laws
variable (h : Φ.Laws p u g Z dZ)
include h

theorem isZeta_prod {l : List Φ.FrameOperator} (hl : ∀ f ∈ l, f.IsZeta p u g) : l.prod.IsZeta p u g := by
  have sm (c d : A) (a b : E ⟶ E) : (c • a) ≫ (d • b) = (c * d) • (a ≫ b) := by rw [Linear.smul_comp, Linear.comp_smul, smul_smul]
  refine List.prod_induction (fun f : Φ.FrameOperator => f.IsZeta p u g) (fun a b ha hb => ?_) ?_ hl
  · refine ⟨fun s => (CommSq.horiz_comp ⟨hb.incl s⟩ ⟨ha.incl s⟩).w, (CommSq.horiz_comp ⟨hb.proj⟩ ⟨ha.proj⟩).w, fun s => ?_, ?_,
      fun s c => (hb.capB s c).mul (ha.capB s c), fun c => (hb.capW c).mul (ha.capW c), fun c => (hb.capX c).mul (ha.capX c)⟩
    · obtain ⟨c, u, k⟩ := ha.aug s
      obtain ⟨d, v, l⟩ := hb.aug s
      exact ⟨_, v.mul u, by have := l.mul k; rwa [sm] at this⟩
    · obtain ⟨c, u, k⟩ := ha.i₀
      obtain ⟨d, v, l⟩ := hb.i₀
      exact ⟨_, v.mul u, by have := l.mul k; rwa [sm] at this⟩
  · exact ⟨fun _ => rfl, rfl, fun _ => ⟨1, isUnit_one, by rw [one_smul]; exact .one⟩, ⟨1, isUnit_one, by rw [one_smul]; exact .one⟩,
      fun _ _ => .one, fun _ => .one, fun _ => .one⟩
theorem isBdry_prod {l : List Φ.FrameOperator} (hl : ∀ f ∈ l, f.IsBdry u g) : l.prod.IsBdry u g := 
  List.prod_induction (fun f : Φ.FrameOperator => f.IsBdry u g) (fun _ _ a b => ⟨b.incl.mul a.incl, b.proj.mul a.proj, b.aug.mul a.aug⟩) ⟨.one, .one, .one⟩ hl
theorem isPolar_mul (hz : z.IsZeta p u g) (pol : z.IsPolar p u g b) (hf : f.IsZeta p u g) :
    (f * z).IsPolar p u g b ∧ (z * f).IsPolar p u g b := by
  obtain ⟨ends, k, t⟩ := (polar_iff h.pre).1 pol
  choose k' t' using ends
  refine ⟨(polar_iff h.pre).2 ⟨fun s => (t' s).after (f.onB s), t.after' (inter_pole h.pre hf).choose_spec.2⟩,
    (polar_iff h.pre).2 ⟨fun s => (t' s).before' (inter_end h.pre hf s).choose_spec.2, ?_⟩⟩
  have := t.before f.onW
  rwa [reassoc_of% hf.proj] at this

theorem riesz (sp : IsSplit (Φ.incl false) Φ.proj) (hz : z.IsZeta p u g) (pol : z.IsPolar p u g b)
    (nil : ∀ a ∈ spanPSupIU p u, IsNilpotent (x a)) (hE : ArtinAllFields.OperatorCalculus.Riesz x (End.of z.onE)) :
    ArtinAllFields.OperatorCalculus.Riesz x (End.of z.onX) ∧ ArtinAllFields.OperatorCalculus.Riesz x (End.of z.onW) ∧ ∀ s, ArtinAllFields.OperatorCalculus.Riesz x (End.of (z.onB s)) := by
  let y := (Ideal.Quotient.mk (nilradical R)).comp x
  have le : spanPSupIU p u ≤ RingHom.ker y := fun a m => Ideal.Quotient.eq_zero_iff_mem.2 (nil a m)
  have back {Y : Cx A} {w : End Y} (h : ArtinAllFields.OperatorCalculus.Riesz y w) : ArtinAllFields.OperatorCalculus.Riesz x w :=
    h.of_ker (fun a e => (Ideal.Quotient.eq_zero_iff_mem (I := nilradical R)).1 e)
      fun a => (isLocalHom_of_le_jacobson_bot (nilradical R) Ideal.radical_le_jacobson).1 _
  have mono {Y T : Cx A} {S d γ} {β : List (Cap r) → Mat E T} {φ : Y ⟶ T} (t : Thru (spanPSupIU p u) S d β γ φ) : Thru (RingHom.ker y) S d β γ φ :=
    ⟨fun a => (t.out a).mono le, fun a => (t.into a).mono le, fun i => mem_nulls_of_le (t.eq i) le⟩
  have hE : ArtinAllFields.OperatorCalculus.Riesz y _ := hE.map _
  obtain ⟨ends, k, t⟩ := (polar_iff h.pre).1 pol
  have hB (s) : ArtinAllFields.OperatorCalculus.Riesz y (End.of (z.onB s)) := riesz_iff.2 fun e => by
    obtain ⟨k, t⟩ := ends s
    obtain ⟨c, hc, i⟩ := inter_end h.pre hz s
    exact (mono t).kills_end (riesz_iff.1 (hE.smul (hc.map y)) e) X_mem fun η => (i η).mono le
  have hX : ArtinAllFields.OperatorCalculus.Riesz y (End.of z.onX) := riesz_iff.2 fun e => by
    obtain ⟨c, hc, i⟩ := inter_pole h.pre hz
    exact (mono t).kills_pole (riesz_iff.1 (hE.smul (hc.map y)) e) X_mem (fun η => (i η).mono le) sp (hz.incl _) hz.proj (riesz_iff.1 (hB _) e)
  exact ⟨back hX, back fun i => ⟨_, (weakKer sp).splitAt (ArtinAllFields.OperatorCalculus.Htpy.null y ⟨.ofEq (hz.incl _)⟩) (ArtinAllFields.OperatorCalculus.Htpy.null y ⟨.ofEq hz.proj⟩)
    (hB _ i).choose_spec (hX i).choose_spec⟩, fun s => back (hB s)⟩

theorem compress [IsCNL R] (et : PEtale p x) (sp : IsSplit (Φ.incl false) Φ.proj) (hz : z.IsZeta p u g) (pol : z.IsPolar p u g b)
    (mem : (spanPSupIU p u).map x ≤ maximalIdeal R) (hE : ArtinAllFields.OperatorCalculus.Riesz ((residue R).comp x) (End.of z.onE))
    (m' : ArtinAllFields.OperatorCalculus.Summand x (End.of z.onE)) (m : ArtinAllFields.OperatorCalculus.Summand x (End.of z.onX)) :
    ∃ Ψ : Frame r m'.P m.P, Ψ.IsCut p (x ∘ u) g ∧ Ψ.Laws p (x ∘ u) g (fun s => m'.act (Z s)) (fun a => m'.act (dZ a)) ∧
      ∀ f : Φ.FrameOperator, f.IsBdry u g → ∃ f' : Ψ.FrameOperator, f'.IsBdry (x ∘ u) g ∧ f'.onE = m'.act f.onE ∧ f'.onX = m.act f.onX := by
  obtain ⟨-, hW, hB⟩ := h.riesz sp hz pol (fun a ha => ⟨1, by simpa using mem (Ideal.mem_map_of_mem x ha)⟩) hE
  obtain ⟨mW, -⟩ := ArtinAllFields.OperatorCalculus.exists_summand hW
  choose mB _ using fun s => ArtinAllFields.OperatorCalculus.exists_summand (hB s)
  let M : Models (z.coeff (ArtinAllFields.OperatorCalculus.hat x)) := ⟨m', m, mW, mB⟩
  have L := h.pre.coeff (ArtinAllFields.OperatorCalculus.hat x)
  have ζ := hz.coeff (ArtinAllFields.OperatorCalculus.hat x)
  have S := sp.coeff (ArtinAllFields.OperatorCalculus.hat x)
  have ff {Y : Cx A} {w : End Y} (m : ArtinAllFields.OperatorCalculus.Summand x w) : IsTermwiseFiniteFree m.P := fun _ => ⟨inferInstance, inferInstance⟩
  refine ⟨M.frame, ⟨ff m', ff m, ff mW, fun s => ff (mB s), S.tri (mB false) mW m (ζ.incl false) ζ.proj, b, M.isPolar L ζ S (pol.coeff _)⟩,
    (M.preLaws L ζ S).laws fun a => ?_, fun f hf => ⟨_, M.isBdry L ζ (hf.coeff _), rfl, rfl⟩⟩
  obtain ⟨D, val, d⟩ := h.deriv a
  obtain ⟨D', hD⟩ := exists_derivation et D (map_span_prime_sup_parameterIdeal x p u).le (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  refine ⟨D', fun c => by simpa using hD (u c) (if a = c then 1 else 0) (by simp [val]), ?_⟩
  have (i : ℤ) : IsAdicComplete (maximalIdeal R) (Q (m.P.X i) (spanPSupIU p (x ∘ u))) := isAdicComplete_of_finite _
  exact (d.tens x (map_span_prime_sup_parameterIdeal x p u).le hD).retract (J := maximalIdeal R) (Y := (ArtinAllFields.OperatorCalculus.hat x).cx.obj X) (P := m.P)
    (fun i => AdicCompletion.of (maximalIdeal R) _) (fun i => dense_of _ (IsNoetherian.noetherian _)) (coefficientGradedMap _ (Φ.capX (some a)))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) m.ι_π

end Laws
end ArtinAllFields.CyclicPatchedModules.Frame
