import Gln.ArtinConjecture.AllFields.PatchedComplexes.Stages.Characters
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Stages.Supports
import Gln.ArtinConjecture.AllFields.PatchedComplexes.BruhatCochains.Semilinear
import Gln.ArtinConjecture.AllFields.PatchedComplexes.BruhatCochains.Main
noncomputable section
open scoped Classical
namespace ArtinAllFields.Pat
open CategoryTheory ArtinSoluble Iwasawa Filter ArtinAllFields.CyclicPatchedModules Fld.Lev
open ArtinAllFields.Cx (IsClassFn part princ unif IsSUnit)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {W Γ Δ : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommGroup Δ] [TopologicalSpace Δ] [IsFiniteZpModule p Δ] (κ : KroneckerClassFamily E W)

namespace Semi

theorem push_sub {j : ℕ} {τ : Γ →ₜ* Γ} {I : Ideal (StageRing W Γ j)} (h : ∀ g : Γ, (StageRing.of W (τ g : Qt Γ j)).1 - (StageRing.of W (g : Qt Γ j)).1 ∈ I) (r) :
    StageRing.push W j τ r - r ∈ I := by
  have key {R G : Type} [CommRing R] [Algebra W R] [CommGroup G] (φ : G →* G) (I : Ideal (MonoidAlgebra R G))
      (h : ∀ g, MonoidAlgebra.of R G (φ g) - MonoidAlgebra.of R G g ∈ I) (r) : MonoidAlgebra.mapDomainAlgHom W R φ r - r ∈ I := by
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ a b => rw [map_add, add_sub_add_comm]; exact add_mem a b
    | single g a => simpa [smul_sub] using I.smul_of_tower_mem a (h g)
  exact key (Qt.map j τ) I (QuotientGroup.mk_surjective.forall.2 h) r

theorem push_sub_lim {τ : Γ →ₜ* Γ} {I : Ideal (Iwasawa (OO W) Γ)} (h : ∀ g, of (OO W) (τ g) - of (OO W) g ∈ I) (r) : push (OO W) τ r - r ∈ I := by
  obtain ⟨a, rfl⟩ := (isLim W Γ).surj r
  rw [← lim_push, ← map_sub]
  refine (isLim W Γ).into_span (s := fun i : StageIndex₂ => .range fun g : Γ => (StageRing.of W (τ g : Qt Γ i.1)).1 - (StageRing.of W (g : Qt Γ i.1)).1)
    (fun _ => Set.range_nonempty _) (fun b hb => ?_) _ fun i => push_sub (fun g => Ideal.subset_span (Set.mem_range_self g)) (a i)
  choose g hg using hb
  obtain rfl := funext hg
  obtain ⟨c, t⟩ : ∃ c, Tendsto g StageUltrafilter₃ (nhds c) := ⟨_, (StageUltrafilter₃.map g).le_nhds_lim⟩
  have := h c
  rwa [← lim_of t, ← lim_of (((map_continuous τ).tendsto c).comp t), ← map_sub] at this

theorem chr_comp (δ : S.Tor N →ₜ* Γ) (τ : Γ →ₜ* Γ) (i : StageIndex₂) (k x) : (chr W (τ.comp δ) i k x).1 = StageRing.push W i.1 τ (chr W δ i k x) := by
  refine Eq.trans ?_ (StageRing.push_of τ _).symm
  simp only [chr, MonoidHom.comp_apply]
  induction toH S i x using QuotientGroup.induction_on; rfl

variable (W Γ) in
theorem chr_at (j : ℕ) (V : ∀ m, Set (ArtinAllFields.Cx.Pl (F.StageField m))) (U : Set S.primes) (e : ∀ u, u ∈ U ↔ ∀ᶠ m in NatHyperfilter, u.1.st m ∈ V m) (x : F.IdeleSequence) :
    ∀ᶠ m in NatHyperfilter, ∀ (δ : S.Tor N →ₜ* Γ) k, chr W δ (j, m) k (ArtinAllFields.Cx.part (V m) (x m)) = StageRing.of W (δ (S.emb k (S.part U (S.localArtinSymbol x))) : Qt Γ j) := by
  obtain rfl : U = {u | ∀ᶠ m in NatHyperfilter, u.1.st m ∈ V m} := Set.ext e
  filter_upwards [(isCharacter_toFiniteTorus S j).lim fun m => ArtinAllFields.Cx.part (V m) (x m)] with m hm δ k
  rw [localArtinSymbol_part] at hm
  exact congrArg (fun q => StageRing.of W (Qt.map j (δ.comp (S.emb k)) q)) hm

theorem mem_one (v u : S.primes) : u ∈ ({v} : Set _) ↔ ∀ᶠ m in NatHyperfilter, u.1.st m ∈ ({v.1.st m} : Set _) := Subtype.ext_iff.trans (StageFunctoriality.st_eq _ _)

variable (W) in
theorem reflect (δ : S.Tor N →ₜ* Γ) (v : S.primes) (a b : Fin N) :
    ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ArtinAllFields.Cx.IsReflect (S.st i.2) (chr W δ i) (chr W (δ.comp (S.perm v (.swap a b))) i) (v.1.st i.2) a b := by
  have P : ∀ (t : S.Tor N) k, S.perm v (.swap a b) t k = S.part {v}ᶜ (t k) * S.part {v} (t (Equiv.swap a b k)) := fun _ _ => rfl
  have p1 : ∀ l y, S.perm v (.swap a b) (S.emb l (S.part {v} y)) = S.emb (Equiv.swap a b l) (S.part {v} y) := fun l y => funext fun k => S.ext_proj fun u => by
    by_cases e : u = v <;> simp [P, proj_part, Sd.emb_apply, apply_ite (S.proj u), e, Equiv.swap_apply_eq_iff]
  have p2 : ∀ l y, S.perm v (.swap a b) (S.emb l (S.part {v}ᶜ y)) = S.emb l (S.part {v}ᶜ y) := fun l y => funext fun k => S.ext_proj fun u => by
    by_cases e : u = v <;> simp [P, proj_part, Sd.emb_apply, apply_ite (S.proj u), e]
  refine StageUltrafilter₃.of_forall fun j => ?_
  have h1 : ∀ᶠ m in NatHyperfilter, ∀ (x : (ArtinAllFields.Cx.Af (F.StageField m))ˣ) l, chr W (δ.comp (S.perm v (.swap a b))) (j, m) l (ArtinAllFields.Cx.part {v.1.st m} x) =
      chr W δ (j, m) (Equiv.swap a b l) (ArtinAllFields.Cx.part {v.1.st m} x) := los fun x =>
    (chr_at (N := N) W Γ j _ _ (mem_one v) x).mono fun m e l => by rw [e, e, ← p1]; rfl
  have h2 : ∀ᶠ m in NatHyperfilter, ∀ (x : (ArtinAllFields.Cx.Af (F.StageField m))ˣ) l, chr W (δ.comp (S.perm v (.swap a b))) (j, m) l (ArtinAllFields.Cx.part (S.st m \ {v.1.st m}) x) =
      chr W δ (j, m) l (ArtinAllFields.Cx.part (S.st m \ {v.1.st m}) x) := los fun x =>
    (chr_at (N := N) W Γ j (fun m => S.st m \ {v.1.st m}) {v}ᶜ (fun u => by
      rw [Set.mem_compl_iff, mem_one, ← Ultrafilter.eventually_not]
      exact eventually_congr (.of_forall fun m => (and_iff_right (.inl ⟨u, u.2, rfl⟩)).symm)) x).mono fun m e l => by
        rw [e, e]; exact congrArg (fun t => StageRing.of W (δ t : Qt Γ j)) (p2 _ _)
  filter_upwards [h1, h2] with m h1 h2 using ⟨fun l x => h1 x l, fun l x => h2 x l⟩

variable (W) in
theorem collide {δ : S.Tor N →ₜ* Γ} {v : S.primes} {a b : Fin N} {τ : Γ →ₜ* Γ} (H : ∀ x, ∃ h, τ x = x * δ (S.coroot v a b h)) :
    ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ r, StageRing.push W i.1 τ r - r ∈ ArtinAllFields.Cx.collision (chr W δ i) (v.1.st i.2) a b := by
  refine StageUltrafilter₃.of_forall fun j => ?_
  suffices ∀ q : Qt Γ j, ∀ᶠ m in NatHyperfilter, (StageRing.of W (Qt.map j τ q)).1 - (StageRing.of W q).1 ∈ ArtinAllFields.Cx.collision (chr W δ (j, m)) (v.1.st m) a b from
    (eventually_all.2 this).mono fun m h => push_sub fun g => h g
  refine QuotientGroup.mk_surjective.forall.2 fun g => ?_
  obtain ⟨y, hy⟩ := H g
  obtain ⟨x, hx⟩ := S.localArtinSymbol_surjective (S.incl v y)
  have pt : S.part {v} (S.incl v y) = S.incl v y := S.ext_proj fun u => by
    rw [proj_part]; split_ifs with e; exacts [rfl, (S.proj_incl_of_ne (mt Subtype.ext e) y).symm]
  filter_upwards [chr_at (N := N) W Γ j _ _ (mem_one v) x] with m e
  let χ : Γ →* _ := (Units.map (Ideal.Quotient.mk (ArtinAllFields.Cx.collision (chr W δ (j, m)) (v.1.st m) a b)).toMonoidHom).comp
    ((StageRing.of W).comp (QuotientGroup.mk' (pw Γ j).toSubgroup))
  have k : _ ∈ ArtinAllFields.Cx.collision (chr W δ (j, m)) (v.1.st m) a b := Ideal.subset_span (Set.mem_range_self (x m))
  rw [e, e, hx, pt] at k
  have k : χ (δ (S.emb a (S.incl v y))) = χ (δ (S.emb b (S.incl v y))) := Units.ext (Ideal.Quotient.eq.2 k)
  have : χ (τ g) = χ g := by
    rw [hy, map_mul, show S.coroot v a b y = S.emb a (S.incl v y) / S.emb b (S.incl v y) from rfl, map_div, map_div, k, div_self', mul_one]
  exact Ideal.Quotient.eq.1 (congrArg Units.val this)

end Semi

open Semi in
theorem real_bruhat (δ : S.Tor (n + 1) →ₜ* Γ) (𝒮 v) (h : S.IsSupport 𝒮) (ig : S.Ignores 𝒮 v) (hv : v.1.place ∈ pPlaces p) (i : Fin n) :
    (real κ).Bruhat δ 𝒮 v i.castSucc i.succ := by
  intro τ inv ref co
  have cg : ∀ r, push (OO W) τ r - r ∈ augIdeal (OO W) (Set.range (δ.comp (S.coroot v i.castSucc i.succ))) := push_sub_lim fun g => by
    obtain ⟨y, hy⟩ := co g
    rw [hy, map_mul, ← mul_sub_one]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, ⟨y, rfl⟩, rfl⟩)
  have rf := Semi.reflect W δ v i.castSucc i.succ
  rw [← ref] at rf
  have into : Into (lim W Γ) (fun t : StageIndex₂ => ArtinAllFields.Cx.collision (chr W δ t) (v.1.st t.2) i.castSucc i.succ)
      (augIdeal (OO W) (Set.range (δ.comp (S.coroot v i.castSucc i.succ)))) := (isLim W Γ).into_span (fun _ => Set.range_nonempty _) fun a ha => by
    choose x hx using ha
    have := cg (lim W Γ fun t : StageIndex₂ => chr W δ t i.succ (ArtinAllFields.Cx.part {v.1.st t.2} (x t)))
    rwa [← lim_push, ← map_sub, (isLim W Γ).congr (b := a)] at this
    filter_upwards [rf] with t e
    rw [Pi.sub_apply, ← Semi.chr_comp, e.here, Equiv.swap_apply_right, ← hx]
  obtain ⟨k, hk⟩ := ArtinAllFields.Cx.exists_bruhat p (v.1.place.locDeg F.G)
  have st : ∀ᶠ t : StageIndex₂ in StageUltrafilter₃, ∃ (a : Fin (v.1.place.locDeg F.G + 1) → StageRing W Γ t.1) (M : _ → SemilinearBlockMatrix (StageRing.push W t.1 τ).toRingHom (stY W δ 𝒮 t)),
      SemilinearBruhat (ArtinAllFields.Cx.collision (chr W δ t) (v.1.st t.2) i.castSucc i.succ) a (p ^ k) M ∧ ∀ J : Finset _, J.card = v.1.place.locDeg F.G →
      (∀ la : ∀ t : StageIndex₂, StageIdeles F t → StageRing W Γ t.1, IsClassFn (S.st t.2) (la t) →
        SInter (v.1.place.locDeg F.G) (M J) (stZ κ δ 𝒮 S la t) (stZ κ δ 𝒮 S (fun t => StageRing.push W t.1 τ ∘ la t) t)) ∧
      ∀ w : F.Prime, w.st t.2 ∉ S.st t.2 → ∀ m, SInter (v.1.place.locDeg F.G) (M J) (stT W δ 𝒮 w m t) (stT W δ 𝒮 w m t) := by
    have snd {P : ℕ → Prop} (h : ∀ᶠ m in NatHyperfilter, P m) : ∀ᶠ t : StageIndex₂ in StageUltrafilter₃, P t.2 := StageUltrafilter₃.of_forall fun _ => h
    filter_upwards [rf, collide W co, snd (agree_ignores h ig), snd v.1.st_spec] with t rf cl ⟨A, hA, ag⟩ sp
    obtain ⟨a, c, M, hc, B⟩ := hk (F.side t.2) (i := i.castSucc) (j := i.succ) (sp.1.2 hv) (sp.2.2.trans (if_pos hv)) rfl (isChar W δ t) rf hA
    obtain ⟨L, hL, H⟩ := of_stage (s := (StageRing.push W t.1 τ).toRingHom) (δ := chr W δ t) (c' := p ^ k) (isChar W (τ.comp δ) t) (fun l x => by
      refine .trans ?_ (Semi.chr_comp (τ.comp δ) τ t l _)
      rw [show τ.comp (τ.comp δ) = δ from ContinuousMonoidHom.ext fun _ => inv _]) (isSupp_supp t.2 𝒮) cl (by rwa [Nat.cast_pow]) B
      fun _ => sys_congr (fun _ _ => rfl) ag
    exact ⟨a, L, hL, fun J hJ => ⟨fun la => (H J hJ).1 _ _ (by rw [← κ.zetaKernel_eq_ker]; apply Zeta.isKernel) fun _ _ => (StageRing.push W t.1 τ).commutes _,
      fun w => (H J hJ).2 _⟩⟩
  obtain ⟨a, st⟩ := Filter.skolem.1 st
  obtain ⟨M, st⟩ := Filter.skolem.1 st
  obtain ⟨b, L, hL, H⟩ := Semi.limit (s := fun t : StageIndex₂ => (StageRing.push W t.1 τ).toRingHom) (σ := (push (OO W) τ).toRingHom) (isLim W Γ) (lim_push τ) into a M
    (st.mono fun _ => And.left)
  have B := hL.bruhat (fun r => by
    change push (OO W) τ (push (OO W) τ r) = r
    rw [push_push, show τ.comp τ = .id Γ from ContinuousMonoidHom.ext inv]; simp) cg
  rw [Nat.cast_pow] at B
  refine ⟨b, k, _, B, fun J hJ => ⟨fun l hl => ?_, fun w hw m => ?_⟩⟩
  · have a := approx_spec hl
    have b : Approx ((push (OO W) τ).toRingHom ∘ l) fun i => StageRing.push W i.1 τ ∘ approx l i := ⟨fun i => by
      obtain ⟨a, b, c⟩ := a.cls i
      exact ⟨a.comp _, by simp +contextual [b], by simp +contextual [c]⟩, fun x => (lim_push τ _).trans (congrArg _ (a.lim x))⟩
    rw [b.Z_eq κ le_rfl]
    exact (H J _ _ _ (st.mono fun t e => (e.2 J hJ).1 _ (a.cls t))).inter
  · have o : ∀ᶠ t : StageIndex₂ in StageUltrafilter₃, (F.prime w).st t.2 ∉ S.st t.2 := StageUltrafilter₃.of_forall fun _ => (S.mem_st (F.prime w)).mono fun m e => mt e.1 (by simpa using hw)
    exact (H J _ _ _ ((st.and o).mono fun t e => (e.1.2 J hJ).2 _ e.2 m)).inter

end ArtinAllFields.Pat
