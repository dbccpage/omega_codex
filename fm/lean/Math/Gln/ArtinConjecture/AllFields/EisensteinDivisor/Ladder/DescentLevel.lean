import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Raising
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Local
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.InitialPoints
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.ProPGroup
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EisensteinLadder.Desc
open ArtinSoluble Gal Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {n : ℕ} {S T : F.Lev} {Th : Theory E O} {𝔰 : Ideal (S.𝔸 O (n + 1))} [IsLocalRing R] {x : Pt O (S.Tor (n + 1)) R} {z : Sd F O n}
  {Ω : Type} [Field Ω] {ι : R →+* Ω}

theorem mem_of_closed (N : Subgroup F.G) [N.Normal] (cl : IsClosed (N : Set F.G)) (hT : ∀ g : F.G, ↑g ∈ pKer T → g ∈ N)
    (hI : ∀ w ∉ S, ∀ g : F.G, ↑g ∈ w.I → g ∈ N) {g : F.G} (hg : ↑g ∈ pKer S) : g ∈ N := by
  let 𝒰 := {U // IsGalPExt p F.G U ∧ UnramOutside F.G U T.set}
  have : Nonempty 𝒰 := ⟨⟨F.G, ⟨F.K.isOpen, le_rfl, fun _ a _ b => mul_mem (mul_mem a b) (inv_mem a), 0, by simp⟩, fun _ _ => inf_le_right⟩⟩
  let Z (U : 𝒰) := {a : F.G | a ∈ N ∧ a.1⁻¹ * g ∈ U.1}
  have c (U) : IsClosed (Z U) := cl.inter ((U.1.isClosed_of_isOpen U.2.1.isOpen).preimage (f := fun a : F.G => a.1⁻¹ * g) (by fun_prop))
  have dir : Directed (· ⊇ ·) Z := by
    rintro ⟨U, ⟨o, l, c, k, e⟩, u⟩ ⟨U', ⟨o', l', c', k', e'⟩, u'⟩
    refine ⟨⟨U ⊓ U', ⟨o.inter o', inf_le_left.trans l, fun a m b m' => ⟨c a m b m'.1, c' a m b m'.2⟩, k + k', fun a m => ?_⟩,
      fun w m => le_inf (u w m) (u' w m)⟩, fun _ m => ⟨m.1, m.2.1⟩, fun _ m => ⟨m.1, m.2.2⟩⟩
    rw [pow_add, pow_mul]; exact ⟨U.pow_mem (e a m) _, e' _ (pow_mem m _)⟩
  have ne : ∀ U, (Z U).Nonempty := by
    rintro ⟨U, h, u⟩
    have : (U.subgroupOf F.G).Normal := ⟨fun a m b => h.conj_mem b b.2 a m⟩
    let W := N ⊔ U.subgroupOf F.G
    have le : U ≤ W.map F.G.subtype := fun a m => ⟨⟨a, h.le m⟩, Subgroup.mem_sup_right m, rfl⟩
    have k : pKer S ≤ W.map F.G.subtype := sInf_le ⟨⟨Subgroup.isOpen_mono le h.isOpen, Subgroup.map_subtype_le _,
      by rintro a m _ ⟨b, m', rfl⟩; exact ⟨_, (inferInstance : W.Normal).conj_mem b m' ⟨a, m⟩, rfl⟩, h.pow_mem.imp fun k e a m => le (e a m)⟩,
      fun w hw a m => ⟨⟨a, m.2⟩, Subgroup.mem_sup_left (hI w hw _ m.1), rfl⟩⟩
    obtain ⟨a, ha, b, hb, e⟩ := Subgroup.mem_sup_of_normal_left.1 ((Subgroup.mem_map_iff_mem F.G.subtype_injective (x := g)).1 (k hg))
    exact ⟨a, ha, by rwa [eq_inv_mul_iff_mul_eq.2 e] at hb⟩
  obtain ⟨a, m⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed Z dir ne (fun U => (c U).isCompact) c
  rw [Set.mem_iInter] at m
  simpa using mul_mem (m this.some).1 (hT (a⁻¹ * g) (Subgroup.mem_sInf.2 fun U h => (m ⟨U, h⟩).2))

def Off (x : Pt O (S.Tor (n + 1)) R) : Prop := ∀ j : Fin n, (S.famIdeal O fun _ => Finset.Ici j.succ).map x ≠ ⊥

theorem exists_generic (P : Th.ComplexesTheorems) (h𝔰 : IsChainPt 𝔰) (h : GalAt Th 𝔰) (hx : Th.IsPointOfSheet x) (le : x.centre ≤ 𝔰) (off : Off x)
    (inj : Function.Injective ι) : ∃ ρ, IsGeneric Th x ι ρ ∧ IsClosed (ρ.ker : Set F.G) := by
  obtain ⟨t, y, o⟩ := h.exists_isOrderRepresentation P h𝔰 hx le
  obtain ⟨ρ, e, gen⟩ := o.isGeneric ι fun j z => off j (by rw [← o.t_eq, (map_eq_zero_iff ι inj).1 z]; simp)
  refine ⟨ρ, gen, isClosed_of_closure_subset fun g m => ?_⟩
  have iff (g) : g ∈ ρ.ker ↔ toMat t (y g) = 1 := by
    rw [MonoidHom.mem_ker, e, ← Matrix.map_one ι ι.map_zero ι.map_one]; exact (Matrix.map_injective inj).eq_iff
  refine (iff g).2 (Matrix.ext fun i l => ?_)
  have := hx.near.complete
  refine (IsHausdorff.eq_iff_smodEq (I := (S.eis O _).map x)).2 fun k => ?_
  rw [smul_eq_mul, Ideal.mul_top]
  let f := Ideal.Quotient.mk ((S.eis O _).map x ^ k)
  suffices ∀ {R' : Type} [CommRing R'] (f : R →+* R'), S.eis O _ ^ k ≤ RingHom.ker (x.map f) → f (toMat t (y g) i l) = f ((1 : Mat n R) i l) from
    this f fun a m => Ideal.Quotient.eq_zero_iff_mem.2 (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ m)
  intro R' _ f hk
  let _ := (x.map f).toAlgebra
  have c := ((o.cont f k hk i l).map (LinearMap.mulLeft _ (f (wt t i l)))).isOpen_ne (f ((1 : Mat n R) i l))
  by_contra ne
  obtain ⟨g', a, b⟩ := mem_closure_iff.1 m _ c (by simpa [toMat] using ne)
  exact a (by rw [← (iff g').1 b]; simp [toMat])

theorem galAt_of (P : Th.ComplexesTheorems) (h : IsChainPt 𝔰)
    (k : ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsDomain R] [IsNoetherianRing R] (x : Pt O (S.Tor (n + 1)) R), Th.IsPointOfSheet x → x.centre = 𝔰 → Off x →
      Prime (p : R) → ∃ ρ, IsGeneric Th x (algebraMap R (FractionRing R)) ρ) : GalAt Th 𝔰 := by
  obtain ⟨X, _, _, x, sh, c, -⟩ := h.exists_sheet P
  obtain ⟨on, _, _, pr, off⟩ := sh.spec P h.large
  obtain ⟨ρ, g⟩ := k X x on c off pr
  exact ⟨X, _, _, _, _, x, _, ρ, sh, c, IsFractionRing.injective X _, g⟩

theorem near (P : Th.ComplexesTheorems) {𝔱} (hs : IsChainPt 𝔰) (ht : IsChainPt 𝔱) (le : 𝔱 ≤ 𝔰) : GalAt Th 𝔰 ↔ GalAt Th 𝔱 := by
  refine ⟨fun h => galAt_of P ht fun R _ _ _ _ x on c off _ =>
    (exists_generic P hs h on (c.trans_le le) off (IsFractionRing.injective R _)).imp fun _ => And.left, ?_⟩
  rintro ⟨R, Ω, _, _, _, y, ι, ρ, sh', c', inj, gen⟩
  obtain ⟨X, _, _, x, sh, c, -, lift⟩ := hs.exists_sheet P
  have on := (sh.spec P hs.large).1
  have on' := (sh'.spec P hs.large).1
  obtain ⟨g, rfl, e⟩ := lift R y on' (c'.trans_le le)
  refine ⟨X, Ω, _, _, _, x, ι.comp g, ρ, sh, c, inj.comp ((injective_iff_map_eq_zero g).2 fun a z => ?_), gen.spans, gen.ker,
    fun w hw φ hφ => ?_, fun w hw a ha => ?_, gen.flag⟩
  · refine on.near.complete.toIsHausdorff.haus a fun k => ?_
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, ← e sh', Ideal.mem_comap, z]; exact zero_mem _
  · rw [gen.hecke w hw φ hφ, (P.atLevel hs.large n).hecke_map x g on.near on' w hw, Polynomial.map_map]
  · rw [gen.loc w hw a ha]; simp [locPoly, Polynomial.map_prod]

theorem chr_toTor {S' : F'.Lev} (le : F' ≤ F) {w : Place p} (hw : w ∈ S') {g : 𝔾 p} (hg : g ∈ F'.G) (i) :
    (x.pull (S'.toTor S _ le)).chr (S'.emb i (S'.loc w g)) = x.chr (S.emb i (S.loc w g)) := by
  rw [Pt.chr_pull, torMap_emb, levelNormHom_loc _ _ le hw hg]

theorem off_raise (hS : S.HasSplitArtinAndInjectiveUnits) (hT : T.HasSplitArtinAndInjectiveUnits) (le : S ≤ T) {x : Pt O (T.Tor (n + 1)) R} (un : T.Unr S x)
    (off : Off (x.pull (S.toTor T _ le_rfl))) : Off x := by
  refine fun j e => off j (famIdeal_eq_bot.2 fun a ha => ?_)
  obtain ⟨b, hb, rfl, -, I⟩ := BaseChange₃.exists_unit_level hS hT le ha
  refine (Finset.prod_congr rfl fun i _ => ?_).trans (famIdeal_eq_bot.1 e b hb)
  rw [Pt.chr_pull, torMap_emb, ← T.prod_incl_proj b]
  simp only [map_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  have hv := T.mem_primes.1 v.2
  by_cases m : v.1.place ∈ S
  · obtain ⟨g, e⟩ := toCl_surjective _ _ (T.proj v b)
    rw [← e, ← cl_of_mem g.2, ← loc_place, levelNormHom_loc _ _ _ hv g.2.2, levelNormHom_loc _ _ _ m g.2.2]
  obtain ⟨τ, hτ, e⟩ := I v m
  rw [show T.incl v (T.proj v b) = T.part {v} b from T.ext_proj fun u => by
    rw [proj_part]; by_cases e : u = v; subst e; simp; simp [e, T.proj_incl_of_ne (Subtype.val_injective.ne e)], e, un _ m τ hτ]
  by_cases g : τ ∈ F.G
  · rw [levelNormHom_loc _ _ _ hv g, S.loc_of_not_mem m]; simp
  · rw [T.loc_of_not_mem_D fun m => g m.2]; simp

theorem level (P : Th.ComplexesTheorems) (L : Th.Levels) (le : S ≤ T) (hS : z.IsAt S) (hT : z.IsAt T) (h : GalAt Th (z.pt T)) : GalAt Th (z.pt S) := by
  refine galAt_of P hS.toIsChainPt fun R _ _ _ _ x on c off _ => ?_
  have inj := IsFractionRing.injective R (FractionRing R)
  generalize algebraMap R (FractionRing R) = ι at inj ⊢
  obtain ⟨x, on', c', un, rfl, low⟩ := exists_raise P L le hS hT on c
  obtain ⟨ρ, gen, cl⟩ := exists_generic P hT.toIsChainPt h on' c'.le (off_raise (P.hypU hS.large) (P.hypU hT.large) le un off) inj
  refine ⟨ρ, gen.spans, fun g => mem_of_closed ρ.ker cl gen.ker fun w hw τ hτ => ?_, fun w hw φ hφ => ?_, fun w hw g hg => ?_, fun v hv => ?_⟩
  · by_cases m : w ∈ T; swap; exact gen.ker τ (inertia_le_pKer m ⟨hτ, τ.2⟩)
    obtain ⟨g, hg, reg⟩ := hT.subset m
    have deep := (hT.deep w m).resolve_left fun m => hw (S.isLevel.pPlaces_subset m)
    have cp (g : F.G) (hg : ↑g ∈ w.D) : (ρ g).charpoly = ∏ i, (Polynomial.X - Polynomial.C (ι (x.chr (T.emb i (T.loc w g))))) :=
      rev_iff.1 (by rw [gen.loc w m g hg]; simp [locPoly, Polynomial.map_prod])
    have co : Commute g τ := Subtype.ext (Place.IsDeep.commute (K := F.K) deep ⟨hg, g.2⟩ ⟨w.I_le_D hτ, τ.2⟩)
    refine sub_eq_zero.1 (eq_zero_of_commute (cp g hg) (inj.comp (exists_distinct hT.has c' m hg reg)) ((co.map ρ).sub_right (.one_right _)) ⟨n + 1, ?_⟩)
    simpa [cp τ (w.I_le_D hτ), un w hw τ hτ] using (ρ τ).aeval_self_charpoly
  · by_cases m : w ∈ T
    · rw [gen.loc w m φ hφ.mem_D, (low.on_iff.1 on').2 w m hw φ hφ]; rfl
    · rw [gen.hecke w m φ hφ, low.hecke on' w m]
  · rw [gen.loc w (le hw) g hg]; simp only [locPoly, chr_toTor le_rfl hw g.2]
  · simpa only [locChr, chr_toTor (S' := S) le_rfl (S.isLevel.pPlaces_subset hv) (Subtype.prop _)] using gen.flag v hv

end ArtinAllFields.EisensteinLadder.Desc
