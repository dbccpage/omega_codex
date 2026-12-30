import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Local.Preliminaries
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Local.SelmerLines
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Raising
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EisensteinLadder.Lo
open ArtinSoluble Gal Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O R Ω : Type} [CommRing O] [IsCoef p O] [CommRing R] [IsLocalRing R]
  [Field Ω] {n : ℕ} {S : F.Lev} {Th : Theory E O} {x : Pt O (S.Tor (n + 1)) R} {ρ : F.G →* Mat n Ω} {𝔰 : Ideal (S.𝔸 O (n + 1))}

local instance cnlA : CA.IsCNL (S.𝔸 O (n + 1)) := {}

theorem isLocalHom_univ_pull_zp (φ : S.LevelClassGroup →ₜ* S.Tor (n + 1)) : IsLocalHom ((Pt.univ O (S.Tor (n + 1))).pull φ).zp := by
  have : IsLocalHom (padicIntHom p O) := ⟨fun a h => by_contra fun c => PComplete.mem_maximalIdeal p O
    (isUnit_of_dvd_unit (by simpa using map_dvd (padicIntHom p O) ((PadicInt.norm_lt_one_iff_dvd a).1 (PadicInt.mem_nonunits.1 c))) h)⟩
  exact ⟨fun a h => isUnit_of_map_unit (mapCoeff S.LevelClassGroup (padicIntHom p O)) a (isUnit_of_map_unit (push O φ) _ h)⟩

theorem ext_line (hc : IsChainPt x.centre) [Algebra (S.𝔸 O (n + 1)) (ResidueField R)]
    (ha : ∀ a, algebraMap _ (ResidueField R) a = residue R (x a)) {i k : Fin (n + 1)} (ne : i ≠ k) :
    ∃ (s : Bool) (b₀ : F.G → ResidueField R), Out s i k ∧ (i.1 + 1 < k.1 ∨ k.1 + 1 < i.1 → b₀ = 0) ∧ ∀ b, IsExt (residualChar x i) (residualChar x k) b →
      (∀ g : F.G, ↑g ∈ pKer S → b g = 0) → (Submodule.span (S.𝔸 O (n + 1)) (Set.range b)).FG →
      (∀ v ∈ S.primes, up v = s → ∃ c, ∀ g : Dec v, b g = c * (residualChar x i g - residualChar x k g)) →
      ∃ a c, ∀ g, b g = a * b₀ g + c * (residualChar x i g - residualChar x k g) := by
  have L := fun {i k} (c : i < k) s ψ => line (κ := ResidueField R) (𝔭 := S.ratios x.centre i k) (s := s) (ψ := ψ) _
    (isLocalHom_univ_pull_zp (O := O) (S.glob i / S.glob k)) (fun a => by rw [ha]; exact residue_eq_zero_iff _) (p_mem_ratios hc)
    (not_collides hc c) fun z => (link hc c z).1
  let ψ := fun g => algebraMap _ (ResidueField R) (rat O S i k g)
  obtain ⟨s, c₀, o, z, H⟩ : ∃ (s : Bool) (c₀ : F.G → ResidueField R), Out s i k ∧ (i.1 + 1 < k.1 ∨ k.1 + 1 < i.1 → c₀ = 0) ∧
      ∀ c, IsSel S (S.𝔸 O (n + 1)) s ψ c → ∃ a x, ∀ g, c g = a * c₀ g + x * (ψ g - 1) := by
    rcases ne.lt_or_gt with c | c
    · obtain ⟨c₀, z, H⟩ := L c false ψ fun g => congrArg _ (zp_of_eq_rat g).symm
      exact ⟨false, c₀, c, fun f => z fun m => by have := (link hc c m).2; omega, H⟩
    · obtain ⟨c₀, z, H⟩ := L c true ψ fun g => congrArg _ ((zp_of_eq_rat g⁻¹).trans (rat_inv g)).symm
      exact ⟨true, c₀, c, fun f => z fun m => by have := (link hc c m).2; omega, H⟩
  have n0 := residualChar_ne x k
  have eψ : ∀ g, ψ g = residualChar x i g / residualChar x k g := fun g => by rw [eq_div_iff (n0 g), ← rat_residualChar x i k, ← ha]
  refine ⟨s, fun g => c₀ g * residualChar x k g, o, fun f => by ext; simp [z f], fun b hb ker fg sp => ?_⟩
  have mul : ∀ g h, b (g * h) / residualChar x k (g * h) = b g / residualChar x k g + ψ g * (b h / residualChar x k h) := fun g h => by
    rw [hb g h, map_mul, eψ]; field_simp [n0 g, n0 h]; ring
  have ct : IsCont (S.𝔸 O (n + 1)) fun g => b g / residualChar x k g := by
    refine isCont_cocycle (S := S) p_mem_max (rat O S i k) (fun _ => of_sub_one _) mul
      (fun g hg => ⟨by rw [rat_apply, toCl_pKer hg]; simp, by rw [ker g hg, zero_div]⟩)
      (fg.of_le (Submodule.span_le.2 (Set.range_subset_iff.2 fun g => ?_)))
    rw [div_eq_inv_mul, ← map_inv, show residualChar x k g⁻¹ = _ from (ha (of O (S.glob k (S.toCl g⁻¹)))).symm, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
  obtain ⟨a, c, e⟩ := H (fun g => b g / residualChar x k g) ⟨mul, ct,
    fun g ⟨w, hw, hg⟩ => by rw [ker g (inertia_le_pKer hw ⟨hg, g.2⟩), zero_div],
    fun v hv u => (sp v hv u).imp fun c h g hg => by rw [h ⟨g, hg⟩, eψ]; field_simp [n0 g]⟩
  exact ⟨a, c, fun g => by rw [(div_eq_iff (n0 g)).1 (e g), eψ]; field_simp [n0 g]⟩

theorem exists_isOrderRepresentation_of_isGeneric (P : Th.ComplexesTheorems) (hc : IsChainPt x.centre) (hx : IsSheet Th x) [Algebra R Ω]
    (inj : Function.Injective (algebraMap R Ω)) (G : IsGeneric Th x (algebraMap R Ω) ρ) : ∃ t y, IsOrderRepresentation Th x t y := by
  have hS := hc.large
  have hU := P.hypU hS
  obtain ⟨ho, _, _, pr, -⟩ := hx.spec P hS
  have := charZero_of_prime pr
  have := charZero_of_injective_algebraMap inj
  let _ := x.toAlgebra
  obtain ⟨T, T1, T2, T3⟩ := exists_trace P hS ho G rfl
  have Or : IsOrder ρ T (residualChar x) := ⟨inj, G.spans, T1, T2, by
    obtain ⟨w, hw, -⟩ := BaseChange₃.exists_deep hS.toFull
    have hv := S.prime_mem_primes.2 hw
    obtain ⟨g, hg⟩ := exists_distinct hc hv
    exact ⟨g, _, hg, fun i => res_localChar hU hc.seed hv i g, (of_rev (generic_loc G hv g)).2⟩⟩
  have key : ∀ i k : Fin (n + 1), i ≠ k → ∃ b₀ : F.G → ResidueField R, (i.1 + 1 < k.1 ∨ k.1 + 1 < i.1 → b₀ = 0) ∧
      ∀ b, IsCoeff R ρ b → IsExt (residualChar x i) (residualChar x k) b → ∃ a c, ∀ g, b g = a * b₀ g + c * (residualChar x i g - residualChar x k g) := fun i k ne => by
    obtain ⟨s, b₀, o, z, H⟩ := ext_line hc (fun _ => rfl) ne
    refine ⟨b₀, z, fun b hb he => H b he (fun g hg => ?_) (Or.fg_coeff _ _ T3 (k := 1) (fun a ha m => ?_) hb) fun v hv u =>
      Or.split_of_flag (up := s) (Dec v).subtype (localChar x v) (res_localChar hU hc.seed hv) (generic_flag G inj hU hc hv fun _ => u)
        (exists_distinct hc hv) o hb he⟩
    · have b1 : b 1 = 0 := by simpa using he 1 1
      simpa [Finsupp.sum_sub_index, sub_smul, G.ker g hg, b1] using hb (.single g 1 - .single 1 1)
    · rw [pow_one] at ha
      rw [Algebra.smul_def, ResidueField.algebraMap_eq, (residue_eq_zero_iff a).2 (Ideal.map_le_iff_le_comap.2 hc.seed.eis_le ha), zero_mul]
  obtain ⟨t, X, Q, ht, sp, res, e⟩ := Or.exists_ot_representation_conj (fun i k f b hb he => by
      obtain ⟨b₀, z, H⟩ := key i k (by omega)
      obtain ⟨a, c, e⟩ := H b hb he
      exact ⟨c, fun g => by simp [e, z f]⟩) fun i k f => (key i k (by omega)).imp fun _ h => h.2
  let y := fun g => (Ot.of t).symm (X g)
  have e : ∀ g, Q⁻¹.val * (toMat t (y g)).map (algebraMap R Ω) * Q.val = ρ g := fun g => by
    rw [mul_assoc, Units.inv_mul_eq_iff_eq_mul]; exact e g
  obtain ⟨pre, co⟩ := pre_of_generic (y := y) G inj hU hc ht res (MulSemiringAction.toAlgEquiv Ω _ (ConjAct.toConjAct Q⁻¹)) e
  have rev : ∀ {g f}, (ρ g).charpolyRev = Polynomial.map (algebraMap R Ω) f → (toMat t (y g)).charpolyRev = f := fun {g f} h =>
    Polynomial.map_injective _ inj (by
      rw [← h, ← rev_map, ← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly, ← e, Matrix.charpoly_mul_comm, Units.mul_inv_cancel_left])
  choose a _ ha using fun j : Fin n => hc.seed.exists_isT hS j.succ
  have teq : ∀ j, Ideal.span {t j} = (S.famIdeal O fun _ => Finset.Ici j.succ).map x := fun j => le_antisymm
    ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_of_dvd _ (pre.associated P hS hx (fun j => (ht j).1) ha j).dvd
      ((fam_le_iff x).1 le_rfl _ (ha j).1))) ((fam_le_iff x).2 fun a ha => Ideal.mem_span_singleton.2 (pre.dvd_U ha j))
  refine ⟨t, y, pre.mul, pre.ker, teq, span_surj sp (Ot.of t).symm.toLinearMap (Ot.of t).symm.surjective, pre.diag hU,
    fun w hw φ hφ => rev (G.hecke w hw φ hφ), fun w hw g hg => rev (G.loc w hw g hg), fun v w => pre.flag w, fun {R'} _ f k hk => ?_⟩
  have te := fun j => fam_le_eis x j ((teq j).le (Ideal.mem_span_singleton_self _))
  rw [Pt.map, ← RingHom.comap_ker, ← Ideal.map_le_iff_le_comap, Ideal.map_pow] at hk
  have nil : ∀ {r}, r ∈ (S.eis O _).map x → IsNilpotent (f r) := fun h => ⟨k, (f.map_pow _ _).symm.trans (hk (Ideal.pow_mem_pow h k))⟩
  let _ := (x.map f).toAlgebra
  let _ := f.toAlgebra
  have : IsScalarTower (S.𝔸 O (n + 1)) R R' := .of_algebraMap_eq fun _ => rfl
  refine isCont_entry_of_isNilpotent (S := S) (t := f ∘ t) p_mem_max (fun j => nil (te j)) (fun g => (y g).map f) (fun g h => by rw [pre.mul, map_orderMul])
    (fun g hg => by simp [pre.ker g hg]) (fun i l => Or.fg_coeff _ _ T3 (k := k) (fun a ha m => mul_eq_zero_of_left (hk ha) m) fun z hz => ?_)
    fun i g => ⟨_, of_sub_one (S.glob i (S.toCl g)), ?_⟩
  · have := congrArg (Algebra.linearMap R R') (co i l z hz)
    simp only [map_finsuppSum, map_smul, map_zero] at this
    exact this
  · have := nil (Ideal.span_le.2 (Set.range_subset_iff.2 te) (pre.diag hU g i))
    rwa [map_sub] at this

theorem exists_univ (P : Th.ComplexesTheorems) (h𝔰 : IsChainPt 𝔰) (h : GalAt Th 𝔰) (hx : Th.IsPointOfSheet x) (le : x.centre ≤ 𝔰) :
    ∃ (X : Type) (_ : CommRing X) (_ : IsLocalRing X) (u : Pt O (S.Tor (n + 1)) X) (f : X →+* R),
      IsSheet Th u ∧ u.centre = 𝔰 ∧ x = u.map f ∧ ∃ t y, IsOrderRepresentation Th u t y := by
  obtain ⟨X, _, _, u, hu, rfl, -, univ⟩ := h𝔰.exists_sheet P
  obtain ⟨f, e, -⟩ := univ R x hx le
  obtain ⟨B, Ω, _, _, _, z, ι, ρ, hz, cz, inj, G⟩ := h
  have oz := (hz.spec P h𝔰.large).1
  have nu := (hu.spec P h𝔰.large).1.near
  obtain ⟨g, rfl, hg⟩ := univ B z oz cz.le
  have gi : Function.Injective g := (injective_iff_map_eq_zero g).2 fun a ha => nu.complete.toIsHausdorff.haus a fun k => by
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, ← hg hz k, Ideal.mem_comap, ha]; exact zero_mem _
  let _ := (ι.comp g).toAlgebra
  exact ⟨X, _, ‹_›, u, f, hu, rfl, e, exists_isOrderRepresentation_of_isGeneric P h𝔰 hu (inj.comp gi) (generic_comp P h𝔰.large G nu oz)⟩

theorem exists_isOrderRepresentation_of_galAt (P : Th.ComplexesTheorems) (h𝔰 : IsChainPt 𝔰) (h : GalAt Th 𝔰) (hx : Th.IsPointOfSheet x) (le : x.centre ≤ 𝔰) : ∃ t y, IsOrderRepresentation Th x t y := by
  obtain ⟨X, _, _, u, f, hu, -, rfl, t, y, H⟩ := exists_univ P h𝔰 h hx le
  exact ⟨_, _, isOrderRepresentation_map P h𝔰.large H f (hu.spec P h𝔰.large).1.near hx⟩

theorem carries (P : Th.ComplexesTheorems) (h : PartA Th n) (hF : F.F1) (hd : S.IsDeep) (hS : S.Large) : Th.Carries S n := by
  intro R _ _ x hx ch a ha
  have hc : IsChainPt x.centre := ⟨hF, hd, hS, hx.near.seed, ch⟩
  have hU := P.hypU hS
  obtain ⟨X, _, _, u, f, hu, cu, rfl, t, y, H⟩ := exists_univ P hc (h hc) hx le_rfl
  rw [← cu] at hc ha
  obtain ⟨ou, _, _, pr, nb⟩ := hu.spec P hS
  have := charZero_of_prime pr
  have ne : ∀ {t y}, IsOrderRepresentation Th u t y → ∀ j, t j ≠ 0 := fun H j z => nb j (by rw [← H.t_eq, z]; simp)
  obtain ⟨y, H⟩ := exists_isOrderRepresentation_of_associated H ((pre_of_isOrderRepresentation H hU hc (ne H)).associated P hS hu (t_mem H hc.seed) (a := a) fun j => ⟨(ha j).1.1, fun i c z => by
    obtain rfl : i = j.castSucc := Fin.ext (by simpa using (link hc c z).2)
    exact (ha j).2⟩)
  have pre := pre_of_isOrderRepresentation H hU hc (ne H)
  obtain ⟨e, k, kt, fl⟩ := exists_point_of_local_flags H pre hU (ne H)
    (Ideal.map_le_iff_le_comap.1 (le_sup_right.trans ((P.le_sheet hS ou.near).trans ou.eq_bot.le)))
  have H' := isOrderRepresentation_map P hS H f ou.near hx
  refine ⟨GPt.map ⟨fun j => (u.chr (tl S j (a j)) : X) - 1, fun g => ⟨y g, e g⟩, k, 0⟩ f,
    ⟨t_mem H' hx.near.seed, H'.spans, fun v w g hg => ((kt v w g hg).map f).2, fun v hv w => ?_,
      fun g i => Ideal.span_le.2 (Set.range_subset_iff.2 (t_mem H' hx.near.seed)) (H'.diag g i)⟩,
    fun w hw φ hφ => (H'.hecke w hw φ hφ).symm, fun j => by simp [tl_eq_ite], fun g m hm => fl (g.comp f) m hm⟩
  obtain ⟨k, hk, T⟩ := pre.tri v hv true fun c => (w c).elim
  exact ⟨k.map f, uni_map hk f, fun g hg => (T g hg).map f⟩
end ArtinAllFields.EisensteinLadder.Lo
