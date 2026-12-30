import Gln.ArtinConjecture.AllFields.BaseChange.Main.Stalk
import Gln.ArtinConjecture.AllFields.BaseChange.IntersectionLength.OneTower
import Gln.ArtinConjecture.AllFields.BaseChange.GenericPoints.Main
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.Torus
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.TwoTowers
import Gln.ArtinConjecture.AllFields.BaseChange.Main.InitialPoints
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.ZetaChangeOfLevel
noncomputable section
namespace ArtinAllFields.BaseChange₃
open ArtinSoluble Iwasawa Fld IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T : F.Lev} {N : ℕ} {O R : Type} [CommRing O] [IsCoef p O]
  [CommRing R] {Th : Theory E O} {ψ ξ : F.G → ℤ_[p]} {ψ' : F'.G → ℤ_[p]}

namespace One
open CutAux
open WittVector (constantCoeff teichmuller)

theorem rank_eq (hS : S.Full) (ψ) : Module.finrank ℤ_[p] (S.homs ℤ_[p]) = splitRank S ψ + inertRank S ψ + 1 := by
  classical
  rw [finrank_homs hS, splitRank, inertRank, ← Finset.card_filter_add_card_filter_not fun v : F.Prime => Van ψ v.place]
  simp only [Finset.filter_filter, add_assoc]

variable [CA.IsCNL R] [PComplete p R] {x : Pt O (S.Tor (N + 1)) R}

set_option maxHeartbeats 800000 in
theorem not_seen (P : Th.ComplexesTheorems) (C : Th.Congruence) (hx : S.IsChart x) (h : IsTowerSeed S ψ ξ x.centre) (l : IsLayer ψ 1 ψ')
    {κ : Type} [Field κ] [IsAlgClosed κ] [CharP κ p] [IsCoef p (WittVector p κ)] {y : R →+* WittVector p κ}
    (hy : RingHom.ker (constantCoeff.comp y) = Th.sheet x ⊔ Ideal.span {(p : R)})
    (te : ∀ t, y (x.chr t) = teichmuller p (constantCoeff (y (x.chr t)))) {d : ℕ} (hd : d + N = (N + 1) * Module.finrank ℤ_[p] (S.homs ℤ_[p]))
    (cm : IsCM (_ ⧸ stalkT Th x y) ∧ ringKrullDim (_ ⧸ stalkT Th x y) = (d + 1 : ℕ) ∧ ringKrullDim (_ ⧸ stalkT Th x y ⊔ tors _ _) = (d + 1 : ℕ))
    {w₀ : Place p} (hw : w₀ ∈ S) (deep : w₀.IsDeep F.G) {g₀ : F.G} (hg₀ : ↑g₀ ∈ w₀.D) (h₀ : ψ g₀ = 1)
    {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] (ι : Γ →ₜ* (S.above l.le).Tor (N + 1)) (hι : ∀ g, ι g ∈ seen _ ψ' w₀ N)
    {f : Iwasawa (WittVector p κ) Γ} (hf : push _ ι f ∈ stalkT Th (bc x l.le) y ⊔ tors _ _) (j : ℕ) :
    (p : Iwasawa (WittVector p κ) (S.Tor (N + 1))) ^ j ∉
      Ideal.span {push _ ((S.above l.le).toTor S _ l.le) (push _ ι f)} ⊔ (stalkT Th x y ⊔ tors _ _) := by
  intro hj
  have su := WittVector.constantCoeff_surjective p (R := κ)
  have tw := h.towers.toIsTwin
  have hv : ¬ Van ψ w₀ := fun k => one_ne_zero (h₀ ▸ k g₀ hg₀)
  have hb : bar ψ g₀ ≠ 0 := by simp [bar, h₀]
  have hS : S.Large := (h.towers.isTowerLayer_above (isLayer_zero ψ)).large
  obtain rfl : d = (N + 1) * splitRank S ψ + ((N + 1) * inertRank S ψ + 1) := by rw [rank_eq hS.toFull ψ] at hd; linarith
  obtain ⟨r, cut⟩ := generic_fibre P hx hy h hw deep hv
  obtain ⟨n, hn, H⟩ := have := hx.isFFinite; C x hx.near hx.etale ψ (IsTowerSeed.towerFor (ξ := ξ) (by rwa [Pt.centre_map])) w₀ hw deep g₀ hg₀ h₀ y te
    (fun _ _ _ => generic_interior P hx hy h) cm.1 ((N + 1) * splitRank S ψ) cm.2.1 F' ψ' l
    (p ^ j * Nat.card (CommGroup.torsion ((S.above l.le).Tor (N + 1))) * (Nat.card (CommGroup.torsion (S.Tor (N + 1))) * r))
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨Fₙ, ψₙ, lₙ⟩ := exists_layer tw.hom (1 + n)
  have l' := l.trans_iff.2 lₙ
  have tw' := (tw.layer l).1
  have hg := (lₙ.spec tw.hom fun e => hb (congrFun e g₀)).2.2.1.conj_mem g₀ g₀.2
  have e : ((S.above l.le).toTor S (N + 1) l.le).comp ((S.above lₙ.le).toTor (S.above l.le) _ l'.le) = (S.above lₙ.le).toTor S _ lₙ.le :=
    ContinuousMonoidHom.ext fun t => funext fun i => Lev.levelNormHom_levelNormHom (S.above lₙ.le) (S.above l.le) S l'.le l.le (fun _ h => h.1) (t i)
  specialize H Fₙ ψₙ lₙ l'.le hg
  rw [← e] at H
  obtain ⟨u, hu⟩ := tw.lam_basis w₀ N
  obtain ⟨f', hf'⟩ := exists_push_sub ι ((S.above lₙ.le).toTor (S.above l.le) _ l'.le) (Λ := lam _ ψ' w₀ N) (fun g =>
    tw'.seen_le l' hw ⟨deep.1, (inf_le_inf_left _ l.le).trans deep.2⟩ (fun k => hb ((tw.van_iff l hw).1 k g₀ hg₀)) (hι g)) f
  refine (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).not_ge (one_tower su H (tw.conj_iterate lₙ hg) (u := u) (h := f') (R := r) (j := j)
    ?_ cm.1 cm.2.1 ?_ (fun k hk => ?_) ?_ ?_ (fun t => e ▸ tw.torsion_le_range lₙ t.2) (fun t => tw'.torsion_le_range l' t.2) ?_ ?_)
  · rw [← augIdeal_topologicalClosure, ← hu, augIdeal_topologicalClosure]
  · rw [cm.2.2, Nat.cast_le]; omega
  · rw [Ideal.map_sup, map_augIdeal, stalkT_map]; exact generic_fixed P hx hy h hw deep hv lₙ h₀ hg hk
  · rwa [Ideal.map_sup, map_augIdeal, stalkT_map]
  · rw [e]
    refine surjective_of_embed _ (embed_of_red su ((generic_embed P hx hy h hw deep hv).trans ?_))
    rw [Ideal.map_sup, map_augIdeal, stalkT_map, sup_assoc]
    exact sup_le_sup_left (aug_le_of_mul fun t => tw.seen_le lₙ hw deep hv) _
  · rw [sup_right_comm]; simpa only [sub_sub_cancel] using Submodule.sub_mem_sup hf hf'
  · rw [← push_push]; exact mem_of_push_sub _ (tw.lam_map l w₀) hf' hj

set_option maxHeartbeats 800000 in
theorem sheet_bc_le_sheet (P : Th.ComplexesTheorems) (C : Th.Congruence) (hx : S.IsChart x) (h : IsTowerSeed S ψ ξ x.centre) (l : IsLayer ψ 1 ψ') :
    Th.sheet (bc x l.le) ≤ Th.sheet x := by
  by_contra hI
  have hS : S.Large := (h.towers.isTowerLayer_above (isLayer_zero ψ)).large
  have st := h.towers.isTowerLayer_above l
  have hx' : (S.above l.le).Near (bc x l.le) := .of_complete (h.above l)
  have := (P.isPrime hS hx).2.2
  have := hx.isFFinite
  obtain ⟨κ, _, _, _, z, hy⟩ := exists_geometric p (Th.sheet x ⊔ Ideal.span {(p : R)}) (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have := isCoef_witt p κ
  have su := WittVector.constantCoeff_surjective p (R := κ)
  obtain ⟨f, hf, f1, f2⟩ := (Common.isPatch hx.etale).exists_isStalk z
  let y := (aug (WittVector p κ) _).toRingHom.comp f
  obtain rfl : constantCoeff.comp y = z := RingHom.ext f1
  have te t : y (x.chr t) = teichmuller p (constantCoeff (y (x.chr t))) :=
    (congrArg (aug _ _) (f2 t)).trans (by rw [map_mul, aug_of, mul_one, AlgHom.commutes]; rfl)
  obtain ⟨eT, eX⟩ := stalk_eq P hS hx (f := f) (y := y) (fun _ => rfl) (fun t => by rw [te]; exact f2 t) l.le st.large hx'
  have := Sheet.IsCoord.charP_residue (PComplete.mem_maximalIdeal p (WittVector p κ))
  have hy' : RingHom.ker ((residue _).comp y) = Th.sheet x ⊔ Ideal.span {(p : R)} := by
    rw [← hy, ← RingHom.comap_ker, ← RingHom.comap_ker, ker_residue, ker_eq_maximalIdeal _ su]
  have t1 t (ht : IsOfFinOrder t) : y (x.chr t) = 1 := by
    have := hy.ge (Ideal.mem_sup_left (P.le_sheet hS hx.near (Ideal.mem_sup_right (Ideal.mem_map_of_mem x (of_sub_one_mem_augIdeal (g := t) ht)))))
    simp only [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at this
    exact (te t).trans ((congrArg _ this).trans (map_one _))
  rw [stalk_sheet P st.large hx' y (generic_interior P hx hy' h l)
    ((Pt.augIdeal_le_ker _).2 fun t ht => Units.ext (by rw [Pt.coe_chr_map, Pt.chr_pull]; exact t1 _ (MonoidHom.isOfFinOrder _ ht)))] at eX
  have e₀ := eT.2.symm.trans (stalk_sheet P hS hx.near y (generic_interior₀ P hx hy' h) ((Pt.augIdeal_le_ker _).2 fun t ht => Units.ext (t1 t ht)))
  obtain ⟨d, hd⟩ : ∃ d, d + N = (N + 1) * Module.finrank ℤ_[p] (S.homs ℤ_[p]) :=
    ⟨(N + 1) * (splitRank S ψ + inertRank S ψ) + 1, by rw [rank_eq hS.toFull ψ]; ring⟩
  have := hf.cnl
  have cm := stalk_cm (W := WittVector p κ) P hS hx hf (fun a => (su a).imp fun b hb => by simpa using hb)
    (Ideal.map_le_iff_le_comap.2 (le_sup_left.trans hy.ge)) (by
      rw [e₀, eT.1, tors, tors, Pt.map_augIdeal]
      refine congrArg (_ ⊔ Ideal.span ·) (Set.image_congr fun t ht => congrArg (· - 1) (Eq.trans ?_ (f2 t).symm))
      erw [← te t, t1 t ht]; simp) hd
  rw [e₀, ← eT.1] at cm
  obtain ⟨w₀, hw, deep, hv⟩ := h.towers.v₀
  obtain ⟨g₀, hg₀, h₀, h₀'⟩ := h.towers.onto w₀ hw hv 1 0
  obtain ⟨Γ, _, _, _, ι, hι⟩ := exists_range (p := p) (exists_seen st.hom w₀ N)
  obtain ⟨Γ', _, _, _, ι', hι'⟩ := exists_range (p := p) (exists_seen (add_mem st.hom st.hom') w₀ N)
  have gen := le_span_of_two (X := stalkT Th (bc x l.le) y ⊔ tors _ _) ι ι' (fun t => by
    have := st.seen_mul w₀ t
    rw [← hι, ← hι'] at this
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, e⟩ := this
    exact ⟨a, b, e⟩) (embed_of_red su (by
      rw [hι, hι', Ideal.map_sup, stalkT_map]
      exact (generic_embed₂ P hx hy h hw deep hv l).trans (sup_le_sup_right le_sup_left _)))
  rw [gen.antisymm (Ideal.span_le.2 Set.inter_subset_left), Ideal.map_span] at eX
  obtain ⟨j, _, ⟨a, ⟨ha, hab⟩, rfl⟩, hj⟩ := exists_gen_pow (PComplete.mem_maximalIdeal p R) hI
    (fun a ha => notMem_maximalIdeal.1 fun k => ha (hy.le ((ker_eq_maximalIdeal _ hf.surj).ge k)))
    (Set.Nonempty.image _ ⟨0, by exact ⟨Ideal.zero_mem _, .inl ⟨0, map_zero _⟩⟩⟩) eX
  rw [e₀, map_natCast] at hj
  obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := hab
  · exact not_seen P C hx h l hy te hd cm hw deep hg₀ h₀ ι (fun g => hι ▸ ⟨g, rfl⟩) ha j hj
  have l' : IsLayer (ψ + (p : ℤ_[p]) • ξ) 1 (ψ' + ξ ∘ Fld.res l.le) :=
    ⟨l.le, fun g => (l.mem_iff g).trans (dvd_add_left (by simp)).symm, fun g => by simp [← l.eq g, mul_add]⟩
  exact not_seen P C hx ⟨h.towers.shift, h.seed, fun i j a b => (h.link i j a b).shift h.towers⟩ l' hy te hd cm hw deep hg₀ (by simp [h₀, h₀']) ι'
    (fun g => hι' ▸ ⟨g, rfl⟩) ha j hj

end One

theorem on_baseChange_of_isTowerSeed [IsLocalRing R] (P : Th.ComplexesTheorems) (C : Th.Congruence) {x : Pt O (S.Tor (N + 1)) R} (hx : Th.IsPointOfSheet x)
    (h : IsTowerSeed S ψ ξ x.centre) (l : IsLayer ψ 1 ψ') : Th.IsPointOfSheet (bc x l.le) := by
  have hS : S.Large := (h.towers.isTowerLayer_above (isLayer_zero ψ)).large
  have hS' := (h.towers.isTowerLayer_above l).large
  have near {B : Type} [CommRing B] [IsLocalRing B] {y : Pt O (S.Tor (N + 1)) B} (hy : S.Near y) (e : x.centre = y.centre) :
      (S.above l.le).Near (bc y l.le) := (hy.bc (P.hypU hS) (P.hypU hS') l.le rfl).2.2 ((e ▸ h : IsTowerSeed S ψ ξ y.centre).above l).seed
  obtain ⟨B, _, _, y, g, rfl, e, c, -⟩ := hx.near.exists_along
  have := c.noetherian
  have := c.isFFinite
  let i := algebraMap B (AdicCompletion (maximalIdeal B) B)
  have fl : i.Flat := RingHom.flat_algebraMap_iff.2 inferInstance
  have : CA.IsCNL (AdicCompletion (maximalIdeal B) B) := {}
  have e' := e.trans (y.centre_map i).symm
  have n : S.Near (y.map i) := .of_complete (e' ▸ h.seed)
  have := n.pComplete
  have le := One.sheet_bc_le_sheet P C ⟨n, inferInstance, c.flat.comp fl, (PEtale.adicCompletion p B _).comp c.etale, inferInstance⟩ (e' ▸ h) l
  refine (P.on_map_iff hS' (near c.near e) (g := g) (near hx.near rfl)).2 (le_trans ?_ ((P.on_map_iff hS c.near hx.near).1 hx))
  rw [← P.comap_sheet hS c fl n, ← Ideal.map_le_iff_le_comap, ← (P.atLevel hS' N).sheet_map _ i (near c.near e) (near n e')]
  exact le

end ArtinAllFields.BaseChange₃
